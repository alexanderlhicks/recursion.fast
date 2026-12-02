#!/usr/bin/env python3
"""`harness/aggregate.py` requires exactly the planned benchmark part and recomputes the score,
and `--rank` ranks provisionally.

  python3 tests/harness/test_aggregate.py

The plan is one job (`split` and `single` both): its part gives ACCEPT, the scores `S` and `S_every`
and the tracks recomputed from the stream's per-step records (their three timed times) with
`rfh.bench.score` (the score the runner wrote is ignored; a hand-computed vector pins it; a run whose
intermediate output was rejected is in the track `final` only); a step record without exactly three
timed times is an organiser ERROR named `malformed`, never comparable, and so is a passed run whose
record is not of the season's shape (`rfh.bench.check_record`: no stream record or no steps, a stream
that kept 2 of its M steps, a duplicated index, a `V_ns` that is not the median of three judged times,
a final output not accepted within its caps), and a part the runner named `malformed` (or
`evaluate.py` named `overhead`, killed at PART_S on the runner's time) is that ERROR; the part
dropped, duplicated, replaced by another part set, or two harness commits give ERROR; a failed part
gives REJECT; a rejected certificate gives REJECT; a REJECT carries its `reject_stage` (the
certificate's, else the failed part's own); a stream flagged truncated (no v6 runner writes one)
is not comparable. The ranking takes, per entry (not per binary) and per track (`final` from `S`,
`every` from `S_every`, read through `score.tracks`), the median of its last three evaluations, a
REJECT, a not comparable run or a run outside the track counting as its worst, and ranks only from
three evaluations; results of different harness commits (whose rules may score in other units) are
ranked apart, one ranking per commit, never in one median; a commit whose results are all ERROR is not
listed.
AGENTS.md §6: with a season that names a machine fingerprint, a benchmark on another machine, or with a
missing or unreadable fingerprint, is an organiser ERROR whatever the entry did (the reason says
which); a rejected certificate stays REJECT; the smoke season (`"any"`) accepts any machine. The score does not depend on `c_P` (AGENTS.md §6), and the result records the runner (AGENTS.md §8) and no CPU model. A stream whose shape
(`M`, `n`) is not the season's (one of them changed, none recorded) is an organiser ERROR
named `lengths`, whatever the entry did; a rejected certificate stays REJECT. A season file whose
`[stream]` shape is malformed is named `lengths` by `--check-machine`, `--organiser-error` (whatever
kind the workflow passed) and `--plan`. A part that ran under a test-only override
(`machine.memcap_override`, `machine.badge_host_root`, `machine.memcap = prlimit`) is an organiser
ERROR named `fingerprint` whatever the entry did, unless the tests' `--allow-test-overrides`, which
records the overrides in `test_overrides` (review LR5 L2).
"""
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import tomllib
from unittest.mock import patch

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
AGG = os.path.join(ROOT, "harness", "aggregate.py")
SEASON = os.path.join(ROOT, "harness", "smoke.toml")
sys.path.insert(0, os.path.join(ROOT, "harness"))
from aggregate import combine  # noqa: E402
from rfh.bench import Params  # noqa: E402
from rfh.evidence import core_commit  # noqa: E402

PLAN = json.loads(subprocess.run([sys.executable, "-I", AGG, "--print-matrix", "split"], capture_output=True,
                                 text=True, check=True).stdout)


FP = "f" * 64
BADGE = {"verify": "d" * 64}
CORE = "a" * 40
ENTRY = {"name": "o/subs:submissions/x", "sha": "a" * 40, "tree": "b" * 40, "pr_ref": "refs/pull/7/head"}
SIGNED_OVERHEAD = 3 * 8 + (133 + 16) * 32  # proof length, trace count, signature index and digests
_S = tomllib.load(open(SEASON, "rb"))["stream"]
SHAPE = {"M": _S["M"], "n": _S["n"]}      # the smoke's shape
N = SHAPE["n"]                            # n_i
M = SHAPE["M"]                            # the smoke's 4 steps


def file_digest(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def part(parts, benchmark="pass", commit=CORE, truncated=False, P=1.0, fp=FP, c_P=1.0, fp_status=None,
         shape=SHAPE, pi=(100, 100), accepted=(True, True), season=SEASON):
    """A part of M steps of P s each; `pi` and `accepted` are output 1's and the final output's (the steps
    between: |π| = 0, accepted); every output judged in three runs of 1 ms."""
    pis, acc = [pi[0]] + [0] * (M - 2) + [pi[1]], [accepted[0]] + [True] * (M - 2) + [accepted[1]]
    steps = [{"index": i, "n": N, "P_timed_s": [P] * 3, "P_service_s": 5.0, "V_runs_ns": [10 ** 6] * 3, "V_ns": 10 ** 6,
              "pi_bytes": size, "file_bytes": size + (SIGNED_OVERHEAD if ok else 0), "signed_proof": ok,
              "accepted": ok, "canaries_accepted": []} for i, (size, ok) in enumerate(zip(pis, acc), 1)]
    r = {"parts": parts.split(","), "benchmark": benchmark, "stage": "done", "reasons": [], "season_sha256": file_digest(season),
         "harness": {"commit": commit, "badge_sha256": BADGE.copy()}, "entry": ENTRY.copy(),
         "machine": {"fingerprint": fp, "fingerprint_status": fp_status or ("ok" if fp else "missing"),
                                                     "fingerprint_reason": None if fp else "RF_MACHINE_FINGERPRINT is not set",
                                                     "runner_name": "rf-bench-1",
                                                     "runner_environment": "self-hosted",
                                                     "runner_labels": ["rf-bench"]}, "prover": {"binary_sha256": "h"},
         "score": {"S": 999.0, "tracks": {"final": "S", "every": "S"}},
         "stream": {"steps": steps, "truncated": truncated, "shape": shape,
                    "statements": [f"{i:064x}" for i in range(1, M + 1)], "canaries": 5,
                    "timed_runs": 3, "service_stats": {"signatures": M, "replays": 3 * M, "mismatches": 0},
                    "calibration": {"c_P": c_P}}}
    return r


def run(tmp, parts, cert_status="ok", plan="split", season=SEASON, flags=(), cert_fields=None):
    files = []
    for k, r in enumerate(parts):
        f = os.path.join(tmp, f"p{len(os.listdir(tmp))}-{k}.json")
        json.dump(r, open(f, "w"))
        files.append(f)
    cert = os.path.join(tmp, f"cert-{len(os.listdir(tmp))}.json")
    json.dump(cert_record(season, cert_status, cert_fields), open(cert, "w"))
    out = os.path.join(tmp, f"out-{len(os.listdir(tmp))}.json")
    subprocess.run([sys.executable, "-I", AGG, "--plan", plan, "--season", season, "--cert", cert, "--out", out, *flags,
                    *files], check=True, capture_output=True)
    return json.load(open(out))


def cert_record(season=SEASON, status="ok", fields=None):
    return {"status": status, "reasons": [] if status != "reject" else ["x"],
            "season_sha256": file_digest(season), "environment": {"core_commit": CORE}, "entry": ENTRY,
            "badge_sha256": BADGE, **(fields or {})}


def main():
    tmp = tempfile.mkdtemp(prefix="rf-agg-", dir=os.environ.get("RF_TEST_TMP"))
    full = [part("calibrate,stream")]
    fails = 0

    def check(r, verdict, what, comparable=None):
        nonlocal fails
        want = (verdict == "ACCEPT") if comparable is None else comparable
        ok = r["verdict"] == verdict and r["comparable"] is want
        print(("ok   " if ok else "FAIL ") + f"{what}: {r['verdict']}, comparable {r['comparable']}")
        fails += not ok

    def holds(ok, what):
        nonlocal fails
        print(("ok   " if ok else "FAIL ") + what)
        fails += not ok
    holds(PLAN == ["all"], f"one benchmark job: {PLAN}")
    r = run(tmp, full)
    check(r, "ACCEPT", "the planned part")
    sc = r.get("score", {})
    one = float(M) * 100         # P_total of M = 4 steps of 1 s, times |π_M| = 100 B
    holds(sc.get("S") == one and sc.get("P_total_s") == float(M) and sc.get("size_factor") == 100
          and sc.get("tracks") == {"final": "S", "every": "S_every"} and sc.get("S_every") == one and sc.get("M") == M
          and not any(k in sc for k in ("size_ref", "size_exponent", "size_unit")),
          f"the score is recomputed from the steps (four steps of 1 s, |π_M| = max |π_i| = 100 B: S = S_every = "
          f"4 s · 100 B = 400 s·B, not the part's 999), both tracks, no size_ref: {sc.get('S')}, {sc.get('tracks')}")
    # the part's timed times tampered (its score field says 999): step 2 at 2, 4 and 3 s, steps 1, 3, 4 at 1 s,
    # |π_1| = 384 KiB, |π_M| = 256 KiB: pass totals 5, 7, 6 s, P_total = 6 s (pass 3), S = 6 · 262,144 =
    # 1,572,864 s·B, S_every = 6 · 393,216 = 2,359,296 s·B
    vec = part("calibrate,stream", pi=(384 << 10, 256 << 10))
    vec["stream"]["steps"][1]["P_timed_s"] = [2.0, 4.0, 3.0]
    vec["stream"]["steps"][1]["P_s"] = 0.5            # a stale per-step field is ignored, recomputed
    sc = run(tmp, [vec]).get("score", {})
    want, want_e = 1572864.0, 2359296.0
    holds(sc.get("S") == want and sc.get("S_every") == want_e and sc.get("final_pi_bytes") == 256 << 10
          and sc.get("max_pi_bytes") == 384 << 10 and sc.get("pass_totals_s") == [5.0, 7.0, 6.0] and sc.get("median_pass") == 3
          and sc.get("size_factor") == 256 << 10 and sc.get("size_factor_every") == 384 << 10,
          f"the aggregation recomputes S and S_every exactly from the tampered times: S {sc.get('S')} = {want}, "
          f"S_every {sc.get('S_every')} = {want_e}")
    bad = part("calibrate,stream")
    bad["stream"]["steps"][1]["P_timed_s"] = [1.0, 1.0]
    r = run(tmp, [bad])
    check(r, "ERROR", "a step with two timed times (a runner fault)")
    holds(r.get("organiser_error") == "malformed" and "score" not in r and any("is malformed" in x for x in r["reasons"]),
          f"... named `malformed`, no score: {r['reasons'][-1:]}")
    check(run(tmp, [bad], cert_status="reject"), "REJECT", "a rejected certificate stays REJECT whatever the stream's record")
    # the record's shape (review LR2 M3): a passed run is scored only from a record of the season's shape
    config = Params.load(SEASON)
    season_digest = file_digest(SEASON)
    def combined(parts, cert_fields=None, **kwargs):
        return combine(config, "split", season_digest, None, cert_record(fields=cert_fields), parts, **kwargs)

    joined = dict(part("calibrate,stream"), parts=["calibrate,stream"])
    r = combined([joined])
    holds(r["verdict"] == "ERROR" and "score" not in r
          and any("parts do not match the plan" in s for s in r["reasons"]),
          "a single comma-containing part cannot satisfy the two-element plan")
    for what, edit in (("no stream record", lambda r: r.update(stream=None)),
                       ("a non-object stream", lambda r: r.update(stream=[1])),
                       ("no steps", lambda r: r["stream"].update(steps=[])),
                       ("2 of its 4 steps kept", lambda r: r["stream"].update(steps=r["stream"]["steps"][:2])),
                       ("steps 1, 2, 4 (one dropped)", lambda r: r["stream"]["steps"].pop(2)),
                       ("a duplicated index", lambda r: r["stream"]["steps"][1].update(index=1)),
                       ("an extra step 5", lambda r: r["stream"]["steps"].append(dict(r["stream"]["steps"][-1], index=M + 1))),
                       ("V_ns not the median of its runs",
                        lambda r: r["stream"]["steps"][1].update(V_runs_ns=[9e8] * 3, V_ns=1.0)),
                       ("two judged times", lambda r: r["stream"]["steps"][1].update(V_runs_ns=[1e6, 1e6])),
                       ("a V_ns with no judged times", lambda r: r["stream"]["steps"][2].pop("V_runs_ns")),
                       ("a non-finite judged time", lambda r: r["stream"]["steps"][0].update(V_runs_ns=[1e6, float("inf"), 1e6])),
                       ("a final output not accepted", lambda r: r["stream"]["steps"][-1].update(accepted=False)),
                       ("a final output rejected when checked again", lambda r: r["stream"]["steps"][-1].update(recheck_rejected=True)),
                       ("a final V above v_cap", lambda r: r["stream"]["steps"][-1].update(V_runs_ns=[2e8] * 3, V_ns=2e8)),
                       ("a final |π| above final_pi_cap", lambda r: r["stream"]["steps"][-1].update(pi_bytes=(512 << 10) + 1)),
                       ("a |π| that is not a size", lambda r: r["stream"]["steps"][1].update(pi_bytes=-1)),
                       ("an intermediate above pi_cap", lambda r: r["stream"]["steps"][0].update(
                           pi_bytes=(1 << 20) + 1, file_bytes=(1 << 20) + 1 + SIGNED_OVERHEAD)),
                       ("an unaccepted intermediate sized below its file size", lambda r: r["stream"]["steps"][0].update(
                           accepted=False, signed_proof=False)),
                       ("an accepted final canary", lambda r: r["stream"]["steps"][-1].update(canaries_accepted=["stmt-bit"])),
                       ("no final canary evidence", lambda r: r["stream"]["steps"][-1].pop("canaries_accepted")),
                       ("zero completed canaries", lambda r: r["stream"].update(canaries=0)),
                       ("one fewer canary than required", lambda r: r["stream"].update(canaries=4)),
                       ("missing canary statements", lambda r: r["stream"].pop("statements")),
                       ("invalid failed canary evidence", lambda r: r["stream"]["steps"][0].update(canary_error="error")),
                       ("a replay mismatch", lambda r: r["stream"]["service_stats"].update(mismatches=1)),
                       ("a passing run with no signatures", lambda r: r["stream"]["service_stats"].update(signatures=0, replays=0)),
                       ("a Boolean replay counter", lambda r: r["stream"]["service_stats"].update(mismatches=False)),
                       ("a non-finite score", lambda r: r["stream"]["steps"][0].update(P_timed_s=[1e308] * 3)),
                       ("a missing replay", lambda r: r["stream"]["service_stats"].update(replays=3 * M - 1)),
                       ("no replay statistics", lambda r: r["stream"].pop("service_stats")),
                       ("a non-object calibration record", lambda r: r["stream"].update(calibration=[1])),
                       ("a benchmark badge mismatch", lambda r: r["harness"].update(badge_sha256={"verify": "b" * 64})),
                       ("no benchmark badge digest", lambda r: r["harness"].pop("badge_sha256")),
                       ("a benchmark season mismatch", lambda r: r.update(season_sha256="b" * 64)),
                       ("no benchmark season digest", lambda r: r.pop("season_sha256")),
                       ("a malformed benchmark season digest", lambda r: r.update(season_sha256=[])),
                       ("a benchmark core mismatch", lambda r: r["harness"].update(commit="b" * 40)),
                       ("a benchmark entry mismatch", lambda r: r["entry"].update(tree="c" * 40)),
                       ("no benchmark entry tree", lambda r: r["entry"].pop("tree")),
                       ("invalid plan parts", lambda r: r.update(parts=[1])),
                       ("invalid reasons", lambda r: r.update(reasons={1: "error"})),
                       ("invalid prover metadata", lambda r: r.update(prover=[1])),
                       ("invalid machine metadata", lambda r: r.update(machine=[1])),
                       ("invalid fingerprint", lambda r: r["machine"].update(fingerprint=[1]))):
        bad = part("calibrate,stream")
        edit(bad)
        r = combined([bad])
        holds(r["verdict"] == "ERROR" and r["comparable"] is False and r.get("organiser_error") == "malformed"
              and "score" not in r and any("is malformed" in x for x in r["reasons"]),
              f"a passed run whose record has {what}: ERROR `malformed`, never scored: {r['reasons'][-1:]}")
    for what, cert_fields in (("missing badge digest", {"badge_sha256": None}),
                              ("wrong season", {"season_sha256": "f" * 64}),
                              ("wrong entry tree", {"entry": dict(ENTRY, tree="f" * 40)}),
                              ("invalid reasons", {"reasons": [1]})):
        r = combined(full, cert_fields=cert_fields)
        holds(r["verdict"] == "ERROR" and r.get("organiser_error") == "malformed" and "score" not in r,
              f"a passing certificate with {what}: ERROR `malformed`, never scored")
    for cert, parts in (([], full), (cert_record(), [[]])):
        r = combine(config, "split", season_digest, None, cert, parts, expected_core=CORE)
        holds(r["verdict"] == "ERROR" and r.get("organiser_error") == "malformed" and r["harness_commit"] == CORE,
              "a non-object receipt is an organiser ERROR retaining the workflow's core")
    invalid = os.path.join(tmp, "invalid-cert.json")
    invalid_out = os.path.join(tmp, "invalid-cert-result.json")
    passing = os.path.join(tmp, "valid-part-for-invalid-cert.json")
    json.dump(full[0], open(passing, "w"))
    cert_prefix = json.dumps(cert_record())[:-1]
    for what, raw in (("incomplete JSON", "[{"),
                      ("a nonstandard JSON constant", cert_prefix + ', "claim": {"extra": NaN}}'),
                      ("an overflowing JSON number", cert_prefix + ', "claim": {"extra": 1e309}}')):
        open(invalid, "w").write(raw)
        subprocess.run([sys.executable, "-I", AGG, "--plan", "split", "--season", SEASON, "--cert", invalid,
                        "--out", invalid_out, "--harness-commit", CORE, passing], check=True, capture_output=True)
        r = json.load(open(invalid_out))
        json.dumps(r, allow_nan=False)
        holds(r["verdict"] == "ERROR" and r.get("organiser_error") == "malformed" and r["harness_commit"] == CORE
              and "score" not in r, f"a certificate with {what} yields strict JSON and retains the workflow's core")
    for what in ("failed early canary batch", "a statement equal to its first child"):
        part_canary = part("calibrate,stream")
        s = part_canary["stream"]
        if what.startswith("failed"):
            for st in s["steps"][:2]:
                del st["canaries_accepted"]
                st["canary_error"] = "badge did not answer"
            s["canaries"] = 2
        else:
            s["statements"][-1] = s["statements"][-2]
            s["canaries"] = 4
        r = combined([part_canary])
        holds(r["verdict"] == "ACCEPT" and (("every" in r["score"]["tracks"]) is (not what.startswith("failed"))),
              f"a valid receipt with {what} retains the correct tracks")
    r = run(tmp, full, flags=("--harness-commit", "b" * 40))
    holds(r["verdict"] == "ERROR" and r.get("organiser_error") == "malformed" and r["harness_commit"] == "b" * 40
          and r["parts"][0]["harness"]["commit"] == CORE,
          "wrong measured core: ERROR attests from the expected core and preserves the measured core")
    r = run(tmp, full, flags=("--entry-name", ENTRY["name"], "--entry-sha", ENTRY["sha"]))
    holds(r["verdict"] == "ERROR" and r.get("organiser_error") == "malformed" and "score" not in r,
          "a selected entry without a fetched tree: ERROR `malformed`, never scored")
    # The actual benchmark must stop before building or executing any candidate code.
    badge = os.path.join(tmp, "badge")
    os.mkdir(badge)
    verify = os.path.join(badge, "verify")
    open(verify, "wb").write(b"organiser test bytes, never executed")
    env = dict(os.environ, RF_ALLOW_PRLIMIT="1", RF_TEST_BADGE_HOST_ROOT="0")
    for var in ("RF_HARNESS_COMMIT", "RF_ENTRY_NAME", "RF_ENTRY_SHA", "RF_ENTRY_TREE", "RF_ENTRY_REF", "GITHUB_ACTIONS"):
        env.pop(var, None)
    for i, (digest, reason) in enumerate(((None, "has no valid badge digest"),
                                          ("b" * 64, "staged badge digest differs"),
                                          (file_digest(verify), "contain only verify"),
                                          (file_digest(verify), "has no badge directory"))):
        if i == 2:
            open(os.path.join(badge, "extra"), "w").close()
        cert = os.path.join(tmp, f"badge-cert-{i}.json")
        data = {"status": "ok", "badge_sha256": {"verify": digest}}
        if i != 3:
            data["badge_dir"] = badge
        json.dump(data, open(cert, "w"))
        out, work = (os.path.join(tmp, f"badge-{label}-{i}") for label in ("out", "work"))
        exe = os.path.join(ROOT, "harness", "evaluate.py")
        subprocess.run([sys.executable, "-I", exe, "bench", "--entry", tmp, "--cert", cert,
                        "--season", SEASON, "--work", work, "--out", out], env=env, capture_output=True, timeout=20)
        r = json.load(open(out))
        holds(r["verdict"] == "ERROR" and r.get("organiser_error") == "malformed" and "prover" not in r
              and any(reason in s for s in r["reasons"]), f"badge handoff stops the benchmark before prover build ({reason})")
    os.unlink(os.path.join(badge, "extra"))
    actual_core = subprocess.check_output(["git", "-C", ROOT, "rev-parse", "HEAD"], text=True).strip()
    wrong_pin = "0" * 40
    archive = os.path.join(tmp, "source-archive")
    os.mkdir(archive)
    with patch.dict(os.environ, dict(env, RF_HARNESS_COMMIT=wrong_pin), clear=True):
        holds(core_commit(archive) == wrong_pin and core_commit(ROOT) == actual_core,
              "a local source archive uses its explicit pin and an actual Git checkout measures HEAD")
        os.environ["RF_HARNESS_COMMIT"] = "bad-pin"
        holds(core_commit(archive) is None, "a local source archive requires a full commit pin")
        os.environ["RF_HARNESS_COMMIT"] = wrong_pin
        for name, value in (("RF_ENTRY_SHA", ENTRY["sha"]), ("GITHUB_ACTIONS", "true")):
            os.environ[name] = value
            holds(core_commit(archive) is None and core_commit(ROOT) == actual_core,
                  f"{name} requires a Git checkout; the explicit pin cannot substitute")
            del os.environ[name]
    workflow = dict(env, RF_HARNESS_COMMIT=actual_core, RF_ENTRY_NAME=ENTRY["name"], RF_ENTRY_SHA=ENTRY["sha"],
                    RF_ENTRY_TREE=ENTRY["tree"], RF_ENTRY_REF=ENTRY["pr_ref"])
    runner = os.path.join(ROOT, "harness", "run-benchmark.py")
    for name, diagnostic_env in (("standalone", dict(env, GITHUB_ACTIONS="true")),
                                 ("selected", dict(workflow, GITHUB_ACTIONS="true"))):
        out, work = (os.path.join(tmp, f"diagnostic-{name}-{label}") for label in ("out", "work"))
        subprocess.run([sys.executable, "-I", runner, "--entry", tmp, "--badge", badge, "--service", "unused",
                        "--bench", "unused", "--season", SEASON, "--work", work, "--out", out],
                       env=diagnostic_env, capture_output=True, timeout=20)
        r = json.load(open(out))
        holds(r["harness"]["commit"] == actual_core and
              (r.get("reject_stage") == "prover" and r["prover"]["error"] == "no prover/*.s file" if name == "standalone"
               else r.get("organiser_error") == "malformed" and "prover" not in r),
              f"GitHub Actions {name} benchmark without a certificate has the right preflight behavior")
    base = {"status": "ok", "badge_dir": badge, "badge_sha256": {"verify": file_digest(verify)},
            "season_sha256": file_digest(SEASON), "environment": {"core_commit": actual_core}, "entry": ENTRY}
    for i, (fields, reason, launch_env) in enumerate((
            ({"environment": {"core_commit": "d" * 40}}, "expected harness commit", workflow),
            ({"environment": {"core_commit": wrong_pin}}, "expected harness commit",
             dict(workflow, RF_HARNESS_COMMIT=wrong_pin)),
            ({"season_sha256": "f" * 64}, "expected season digest", workflow),
            ({"entry": dict(ENTRY, tree="d" * 40)}, "entry.tree", workflow),
            ({"season_sha256": "f" * 64, "entry": {}}, "expected season digest", env))):
        cert = os.path.join(tmp, f"launch-cert-{i}.json")
        json.dump(dict(base, **fields), open(cert, "w"))
        out, work = (os.path.join(tmp, f"launch-{label}-{i}") for label in ("out", "work"))
        subprocess.run([sys.executable, "-I", exe, "bench", "--entry", tmp, "--cert", cert,
                        "--season", SEASON, "--work", work, "--out", out], env=launch_env, capture_output=True, timeout=20)
        r = json.load(open(out))
        holds(r["verdict"] == "ERROR" and r.get("organiser_error") == "malformed" and "prover" not in r
              and any(reason in s for s in r["reasons"]), f"planned binding stops the benchmark before prover build ({reason})")
    unjudged = part("calibrate,stream", accepted=(False, True))
    for k in ("V_ns", "V_runs_ns"):
        unjudged["stream"]["steps"][0].pop(k)
    unjudged["stream"]["steps"][0]["check_error"] = "`verify: exit -11`"
    r = run(tmp, [unjudged])
    check(r, "ACCEPT", "an intermediate output whose check crashed (no judged times): the record's shape holds")
    holds(r["score"]["tracks"] == {"final": "S"}, f"... in `final` only: {r['score'].get('tracks_reason')}")
    mal = part("calibrate,stream", benchmark="error")
    mal["organiser_error"] = "malformed"
    holds(run(tmp, [mal]).get("organiser_error") == "malformed", "a part the runner named `malformed` is that ERROR")
    ovh = part("calibrate,stream", benchmark="error")
    ovh["stage"], ovh["organiser_error"] = "stream", "overhead"      # evaluate.py's part killed at PART_S
    r = run(tmp, [ovh])
    holds(r["verdict"] == "ERROR" and r.get("organiser_error") == "overhead" and r.get("reject_stage") is None,
          f"a part evaluate.py named `overhead` (killed at PART_S on the runner's time) is that ERROR: {r['verdict']}")
    r = run(tmp, [part("calibrate,stream", accepted=(False, True))])
    check(r, "ACCEPT", "an intermediate output rejected (the final accepted)")
    holds(r["score"]["tracks"] == {"final": "S"} and "output 1 rejected by acc" in r["score"]["tracks_reason"]["every"],
          f"... scored in `final` only, recomputed: {r['score'].get('tracks_reason')}")
    r = run(tmp, full)
    check(run(tmp, full, plan="single"), "ACCEPT", "the single plan's one part")
    check(run(tmp, []), "ERROR", "the part missing")
    check(run(tmp, full + full), "ERROR", "the part duplicated")
    check(run(tmp, [part("calibrate")]), "ERROR", "a part without the stream")
    check(run(tmp, [part("calibrate,stream,extra")]), "ERROR", "a part with a part the plan does not name")
    check(run(tmp, [part("calibrate,stream", commit="b" * 40), part("calibrate,stream")]), "ERROR",
          "parts from two harness commits")
    check(run(tmp, [part("calibrate,stream", benchmark="fail")]), "REJECT", "a failed part")
    check(run(tmp, full, cert_status="reject"), "REJECT", "a rejected certificate")
    # the reject stage, carried through: the certificate's first, else the failed part's own
    stages = []
    for st in ("prover", "request", "check", "timed-pass", "stream-cap"):
        f = part("calibrate,stream", benchmark="fail")
        f["reject_stage"] = st
        stages.append((st, run(tmp, [f]).get("reject_stage"), run(tmp, [f], cert_status="reject").get("reject_stage")))
    holds(all(got == st and cert == "certificate" for st, got, cert in stages)
          and run(tmp, [], cert_status="reject").get("reject_stage") == "certificate"
          and "reject_stage" not in run(tmp, full) and "reject_stage" not in run(tmp, [mal])
          and run(tmp, [part("calibrate,stream", benchmark="fail")]).get("reject_stage") is None,
          f"a REJECT carries its reject stage (a failed part's own, `certificate` for a rejected certificate first; "
          f"none recorded by an older runner: None); an ACCEPT or ERROR none: {stages}")
    check(run(tmp, [part("calibrate,stream", truncated=True)]), "ACCEPT", "a stream flagged truncated", comparable=False)
    holds("duel" not in r and "incumbent" not in r and "cpu_models" not in r and "mixed_cpu" not in r,
          "no duel, incumbent or CPU-model field")
    holds(r.get("runner") == {"name": "rf-bench-1", "environment": "self-hosted", "labels": ["rf-bench"]},
          f"the runner is recorded: {r.get('runner')}")
    holds(run(tmp, [part("calibrate,stream", c_P=1.7)])["score"]["S"] == one,
          "c_P does not scale the score: c_P = 1.7 gives the same S")

    # AGENTS.md §6: the season's machine fingerprint
    fixed = os.path.join(tmp, "fixed.toml")
    open(fixed, "w").write(open(SEASON).read().replace('fingerprint = "any"', f'fingerprint = "{FP}"'))
    A = "calibrate,stream"
    r = run(tmp, [part(A, season=fixed)], season=fixed)
    check(r, "ACCEPT", "the season's fingerprint: comparable")
    holds({k: r["machine"][k] for k in ("fingerprint", "expected", "matches")} == {"fingerprint": FP, "expected": FP, "matches": True},
          f"... recorded: {r['machine']}")
    holds("microcode" not in r["machine"], f"the microcode revision is not published: {r['machine']}")
    for prt, why in ((part(A, fp="e" * 64), "mismatched (fingerprint " + "e" * 64), (part(A, fp=None), "missing (RF_MACHINE"),
                     (part(A, fp=None, fp_status="unreadable"), "unreadable"),
                     (part(A, benchmark="fail", fp="e" * 64), "mismatched")):
        r = run(tmp, [prt], season=fixed)
        check(r, "ERROR", f"fingerprint {why.split()[0]} (benchmark {prt['benchmark']}): the organiser's ERROR")
        holds(any(f"machine fingerprint is {why}" in x for x in r["reasons"]), f"... the reason says which: {r['reasons'][-1:]}")
    check(run(tmp, [], cert_status="reject", season=fixed), "REJECT", "a rejected certificate (no benchmark) stays REJECT")
    # review LR5 L2: a part run under a test-only override is the organiser's ERROR (`fingerprint`), unless the
    # tests' --allow-test-overrides, which records them
    for what, extra in (("RF_ALLOW_PRLIMIT=1", {"memcap": "prlimit", "memcap_override": True}),
                        ("the prlimit fallback, unrecorded override", {"memcap": "prlimit"}),
                        ("RF_TEST_BADGE_HOST_ROOT=1", {"memcap": "systemd", "badge_host_root": True})):
        for bench in ("pass", "fail"):
            prt = part(A, benchmark=bench, season=fixed)
            prt["machine"].update(extra)
            r = run(tmp, [prt], season=fixed)
            check(r, "ERROR", f"a part run under a test-only override ({what}, benchmark {bench}): the organiser's ERROR")
            holds(r.get("organiser_error") == "fingerprint" and "score" not in r
                  and any("test-only overrides" in x for x in r["reasons"]), f"... named fingerprint: {r['reasons'][-1:]}")
        prt = part(A, season=fixed)
        prt["machine"].update(extra)
        r = run(tmp, [prt], season=fixed, flags=["--allow-test-overrides"])
        check(r, "ACCEPT", f"... with the tests' --allow-test-overrides ({what})")
        holds(bool(r.get("test_overrides")), f"... the overrides recorded: {r.get('test_overrides')}")
    prt = part(A, season=fixed)
    prt["machine"]["memcap"] = "systemd"
    check(run(tmp, [prt], season=fixed), "ACCEPT", "a part under systemd scopes and no override: ACCEPT")
    # the named organiser errors (they never count against the author in the bot's fair order)
    holds(run(tmp, [part(A, fp="e" * 64)], season=fixed).get("organiser_error") == "fingerprint", "a fingerprint ERROR is named")
    drift = part(A, benchmark="error")
    drift["organiser_error"] = "drift"
    holds(run(tmp, [drift]).get("organiser_error") == "drift", "a drift ERROR is named")
    cache = part(A, benchmark="error")
    cache["organiser_error"] = "cache"
    holds(run(tmp, [cache]).get("organiser_error") == "cache", "a cache ERROR is named")
    holds(run(tmp, [part(A, benchmark="error")]).get("organiser_error") is None, "an unnamed harness ERROR is not named")
    holds("organiser_error" not in run(tmp, full), "an ACCEPT names no organiser error")
    out = os.path.join(tmp, "org-error.json")
    subprocess.run([sys.executable, "-I", AGG, "--organiser-error", "setup", "--reason", "setup failure", "--season", SEASON,
                    "--out", out, "--harness-commit", "a" * 40, "--job", "o/r/actions/runs/1/attempts/1"], check=True,
                   capture_output=True)
    o = json.load(open(out))
    holds((o["verdict"], o["comparable"], o["organiser_error"], o["harness_commit"], o["job"]) ==
          ("ERROR", False, "setup", "a" * 40, "o/r/actions/runs/1/attempts/1") and "setup failure" in o["reasons"][0],
          f"--organiser-error writes a named ERROR result: {o['reasons']}")
    cm = lambda env, season: subprocess.run([sys.executable, "-I", AGG, "--check-machine", "--season", season],  # noqa: E731
                                            capture_output=True, text=True, check=True, env=env).stdout.strip()
    noenv = {k: v for k, v in os.environ.items() if k != "RF_MACHINE_FINGERPRINT"}
    holds(cm(noenv, SEASON) == "" and "is missing" in cm(noenv, fixed),
          f"--check-machine: the smoke accepts any machine; a fixed season names a missing fingerprint: {cm(noenv, fixed)!r}")
    check(run(tmp, [part(A, fp="e" * 64)]), "ACCEPT", "the smoke season (\"any\") accepts any fingerprint")
    # the season's stream shape: a stream of another shape is the organiser's ERROR, never comparable
    for sh, what in ((dict(SHAPE, n=SHAPE["n"] + 1), "n changed"), (dict(SHAPE, M=SHAPE["M"] - 1), "one step fewer"),
                     (dict(SHAPE, chains=4), "an extra key (v6's four chains)"), (None, "none recorded")):
        for bench in ("pass", "fail"):
            r = run(tmp, [part(A, benchmark=bench, shape=sh)])
            check(r, "ERROR", f"a stream shape not the season's ({what}; benchmark {bench}): the organiser's ERROR")
            holds(r.get("organiser_error") == "lengths" and any("is not the season's" in x for x in r["reasons"]),
                  f"... named `lengths`, the reason says so: {r['reasons'][-1:]}")
    check(run(tmp, [part(A, shape=None)], cert_status="reject"), "REJECT",
          "a rejected certificate stays REJECT whatever the stream's shape")
    # a malformed [stream] shape in the season file: named `lengths` in every mode, never a crash
    smoke_text = open(SEASON).read()
    for what, text in (("n above leafCap = 2^20", smoke_text.replace("\nn = 6 ", "\nn = 1048577 ")),
                       ("n zero", smoke_text.replace("\nn = 6 ", "\nn = 0 ")),
                       ("no M", smoke_text.replace("\nM = 4\n", "\n")),
                       ("an even timed_runs", smoke_text.replace("\ntimed_runs = 3 ", "\ntimed_runs = 2 "))):
        assert text != smoke_text
        bad = os.path.join(tmp, f"bad-{len(os.listdir(tmp))}.toml")
        open(bad, "w").write(text)
        why = cm(noenv, bad)
        holds(why.startswith("the season file's [stream] shape is malformed"),
              f"--check-machine names a season with {what} as the organiser's problem: {why!r}")
        out = os.path.join(tmp, f"org-len-{len(os.listdir(tmp))}.json")
        subprocess.run([sys.executable, "-I", AGG, "--organiser-error", "fingerprint", "--reason", why + " (checked in the setup job)",
                        "--season", bad, "--out", out, "--harness-commit", "a" * 40], check=True, capture_output=True)
        o = json.load(open(out))
        holds(o["organiser_error"] == "lengths" and o["verdict"] == "ERROR" and o["reasons"][0].count("is malformed") == 1
              and o["schema"] == "recursion.fast/v6/result-1",
              f"... and --organiser-error (passed `fingerprint` by the workflow) names it `lengths`: {o['reasons']}")
        r = run(tmp, full, season=bad)
        check(r, "ERROR", f"--plan with a season with {what}: the organiser's ERROR")
        holds(r.get("organiser_error") == "lengths" and any("is malformed" in x for x in r["reasons"]),
              f"... named `lengths`: {r['reasons'][-1:]}")
    check(run(tmp, [part(A, fp=None)]), "ACCEPT", "... and none")
    check(run(tmp, [part(A, fp=FP), part(A, fp="e" * 64)], season=fixed), "ERROR",
          "two parts (a plan error first) with different fingerprints")

    def res(S, verdict="ACCEPT", when="t", e="e", comparable=None, binary=None, every=True, commit=None):
        """A result scoring S in `final` and S + 100 in `every` (S_every, read through score.tracks)."""
        return {"verdict": verdict, "harness_commit": commit, "comparable": (verdict == "ACCEPT") if comparable is None else comparable,
                "finished": when, "entry": {"name": e}, "prover_sha256": binary or when,
                "score": {"S": S, **({"S_every": S + 100} if every else {}),
                          "tracks": {"final": "S", **({"every": "S_every"} if every else {})}} if S is not None else {}}
    rk = os.path.join(tmp, "rank.json")
    files = []
    for k, r in enumerate([res(3.0, when="1"), res(1.0, when="2", every=False), res(2.0, when="3"), res(9.0, when="4"),
                           res(None, "REJECT", when="0", e="g"), res(1.5, when="1", e="g"), res(1.0, when="2", e="g"),
                           res(0.5, "ERROR", when="5", e="g"),
                           res(5.0, when="1", e="t"), res(0.9, when="2", e="t", comparable=False),
                           res(0.9, when="3", e="t", comparable=False), res(1.0, when="4", e="t"),
                           res(0.1, when="1", e="one")]):
        files.append(os.path.join(tmp, f"r{k}.json"))
        json.dump(r, open(files[-1], "w"))
    subprocess.run([sys.executable, "-I", AGG, "--rank", "--out", rk, *files], check=True, capture_output=True)
    rks = json.load(open(rk))["rankings"]
    holds(len(rks) == 1 and rks[0]["harness_commit"] is None, f"one harness commit, one ranking: {len(rks)}")
    rows = {x["entry"]: x for x in rks[0]["entries"]}
    holds(rows["e"]["median_S"] == 2.0 and rows["e"]["evaluations"] == 4 and rows["g"]["median_S"] == 1.5
          and rows["g"]["failures"] == 1 and rows["g"]["evaluations"] == 3,
          f"ranking per entry, though every run has its own binary: median of the last three (e: 1, 2, 9 → 2), a REJECT "
          f"as the worst (g: fail, 1.5, 1 → 1.5), ERROR not counted: {rows['e']}, {rows['g']}")
    holds(rows["t"]["median_S"] == "failed" and rows["t"]["not_scored"] == 2,
          f"truncated (not comparable) runs count as infinite (5, trunc, trunc, 1 → failed): {rows['t']}")
    holds(isinstance(rows["one"]["median_S"], str) and "unranked" in rows["one"]["median_S"],
          f"an entry with fewer than three evaluations is not ranked: {rows['one']}")
    holds(rows["e"]["median_S_every"] == 109.0 and rows["e"]["last_three_every"] == ["failed or not scored", 102.0, 109.0]
          and rows["g"]["median_S_every"] == 101.5 and rows["t"]["median_S_every"] == "failed"
          and "unranked" in rows["one"]["median_S_every"],
          f"the track `every` is ranked the same way from each run's S_every, a run outside it counting as infinite "
          f"(e: ∞, 102, 109 → 109): {rows['e']['last_three_every']}")
    # results of different harness commits are ranked apart (a pin's rules fix the score's units:
    # seconds under one, seconds · bytes under the next), never in one median (final review LOW)
    files = []
    for k, r in enumerate([res(1.0, when="1", commit="old"), res(2.0, when="2", commit="old"), res(3.0, when="3", commit="old"),
                           res(4e5, when="4", commit="new"), res(5e5, when="5", commit="new"), res(6e5, when="6", commit="new"),
                           res(0.5, when="1", e="x", commit="old"), res(0.6, when="2", e="x", commit="old"),
                           res(7e5, when="6", e="x", commit="new"),
                           res(None, "ERROR", when="9", commit="errors-only"), res(None, "ERROR", when="9", e="x", commit="old")]):
        files.append(os.path.join(tmp, f"m{k}.json"))
        json.dump(r, open(files[-1], "w"))
    subprocess.run([sys.executable, "-I", AGG, "--rank", "--out", rk, *files], check=True, capture_output=True)
    rks = json.load(open(rk))["rankings"]
    by = {x["harness_commit"]: {y["entry"]: y for y in x["entries"]} for x in rks}
    holds([x["harness_commit"] for x in rks] == ["new", "old"] and by["old"]["e"]["median_S"] == 2.0
          and by["new"]["e"]["median_S"] == 5e5 and by["old"]["e"]["evaluations"] == 3
          and "unranked" in by["old"]["x"]["median_S"] and "unranked" in by["new"]["x"]["median_S"],
          f"two harness commits, two rankings (the latest first), no median across them: e {by['old']['e']['median_S']} "
          f"(old) and {by['new']['e']['median_S']} (new), x unranked in both (2 + 1 evaluations); a commit whose results "
          f"are all ERROR is not listed, and an ERROR's later time does not order the commits: {list(by)}")
    # a part without its runner's final record (`stage: done`) is never a pass (review R3 H3)
    died = part("calibrate,stream", benchmark="incomplete")
    died["stage"] = "stream"
    check(run(tmp, [died]), "ERROR", "a part left by a runner that died after its checkpoint (benchmark: incomplete)")
    nostage = part("calibrate,stream")
    del nostage["stage"]
    check(run(tmp, [nostage]), "ERROR", "a part saying `pass` without `stage: done`")
    # the build's output is the entry's text: printable and capped in the result (L3)
    noisy = part("calibrate,stream")
    noisy["prover"] = {"binary_sha256": "h", "log": "x.s:1: Error: \x1b[31m`evil`\u202e" + "y" * 10000}
    log = run(tmp, [noisy])["parts"][0]["prover"]["log"]
    holds(len(log) <= 4000 and all(32 <= ord(ch) < 127 or ch == "\n" for ch in log) and "`" not in log,
          f"the prover build's log in the result is printable ASCII, no backtick, at most 4000 characters ({len(log)})")
    # the measured entry from the attest job's inputs (review R3 M2)
    r = run(tmp, full, flags=("--entry-name", "o/subs:submissions/x", "--entry-sha", "a" * 40, "--entry-tree", "b" * 40,
                              "--pr-ref", "refs/pull/7/head"))
    holds(r.get("entry", {}).get("sha") == "a" * 40 and r["entry"].get("name") == "o/subs:submissions/x"
          and r["entry"].get("tree") == "b" * 40 and r["entry"].get("pr_ref") == "refs/pull/7/head",
          f"the result names the measured entry commit: {r.get('entry')}")
    print(f"{fails} failure(s)")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
