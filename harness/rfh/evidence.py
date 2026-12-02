"""Measurements shared by the certificate and benchmark jobs."""
import hashlib
import json
import math
import os
import re
import subprocess

CORE_SHA = re.compile(r"[0-9a-f]{40}")


def file_sha256(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def _finite_float(token):
    value = float(token)
    if not math.isfinite(value):
        raise ValueError("non-finite number in receipt")
    return value


def read_receipt(path):
    """Read the job's artifact, returning None for unreadable or invalid JSON."""
    try:
        with open(path, "rb") as f:
            return json.load(f, parse_float=_finite_float, parse_constant=_finite_float)
    except (OSError, ValueError, RecursionError):
        return None


def badge_digest(record):
    """The required digest of the executable in a badge record, or None."""
    verify = record.get("verify") if isinstance(record, dict) else None
    return verify if isinstance(verify, str) and re.fullmatch(r"[0-9a-f]{64}", verify) else None


def entry_identity():
    """The workflow's selected entry and the tree independently resolved by this job's fetch."""
    names = {"name": "RF_ENTRY_NAME", "sha": "RF_ENTRY_SHA", "tree": "RF_ENTRY_TREE", "pr_ref": "RF_ENTRY_REF"}
    return {key: os.environ[var] for key, var in names.items() if os.environ.get(var)}


def git_checkout_required():
    return bool(os.environ.get("RF_ENTRY_SHA")) or os.environ.get("GITHUB_ACTIONS") == "true"


def core_commit(root):
    """Read this checkout's Git HEAD, or the explicit pin for a local source archive."""
    if os.path.lexists(os.path.join(root, ".git")):
        try:
            commit = subprocess.check_output(["git", "-C", root, "rev-parse", "--verify", "HEAD"],
                                             stderr=subprocess.DEVNULL, text=True, timeout=30).strip()
        except (OSError, subprocess.SubprocessError):
            return None
    elif git_checkout_required():
        return None
    else:
        commit = os.environ.get("RF_HARNESS_COMMIT", "")
    return commit if CORE_SHA.fullmatch(commit) else None


def check_binding(cert, part, season_sha, expected_core=None, expected_entry=None):
    """Match benchmark measurements to the certificate and the policy chosen for the job."""
    if cert.get("season_sha256") != season_sha or part.get("season_sha256") != season_sha:
        raise ValueError("the certificate and benchmark must both name the expected season digest")
    env, harness = cert.get("environment"), part.get("harness")
    core = harness.get("commit") if isinstance(harness, dict) else None
    if not isinstance(core, str) or not CORE_SHA.fullmatch(core):
        raise ValueError("the benchmark did not measure a valid harness commit")
    if not isinstance(env, dict) or env.get("core_commit") != core or (expected_core is not None and core != expected_core):
        raise ValueError("the certificate and benchmark must both name the expected harness commit")
    certified_badge = badge_digest(cert.get("badge_sha256"))
    if not certified_badge or badge_digest(harness.get("badge_sha256")) != certified_badge:
        raise ValueError("the benchmark badge digest does not match the certificate")
    certified_entry, measured_entry = cert.get("entry"), part.get("entry")
    if not isinstance(certified_entry, dict) or not isinstance(measured_entry, dict):
        raise ValueError("the certificate and benchmark must both record the entry")
    expected_entry = expected_entry or {}
    if "sha" in expected_entry and not all(expected_entry.get(k) for k in ("name", "sha", "tree")):
        raise ValueError("the selected entry is missing its name, commit or fetched tree")
    for field in ("name", "sha", "tree", "pr_ref"):
        expected = expected_entry.get(field)
        certified, measured = certified_entry.get(field), measured_entry.get(field)
        if field == "name" and expected is None and certified is None:
            continue       # local benchmark names default to the working directory's basename
        if certified != measured or (expected is not None and measured != expected):
            raise ValueError(f"the certificate and benchmark must agree on entry.{field}")
