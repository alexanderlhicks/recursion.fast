#!/usr/bin/env python3
"""The evaluation of one entry, in the harness order (TRUSTED RUNTIME; AGENTS.md §4,
§6, §8, §9).

  python3 -I harness/evaluate.py cert  --entry ENTRY --org ORG --work WORK --out CERT.json [--nanoda]
                                       [--season harness/season.toml]
  python3 -I harness/evaluate.py bench --entry ENTRY --cert CERT.json --work WORK --out RESULT.json
                                       [--season harness/season.toml] [--parts PARTS]
  python3 -I harness/evaluate.py all   --entry ENTRY --org ORG --work WORK --out RESULT.json [...]

ENTRY: `claim.json` (the declared numbers: `error`, `completeness_error` as "a/b" strings, `qV`,
`fuel_base`, `fuel_per_word` as integers), `lean/*.lean` (the solution; `lean/Solution.lean`
defines `RecursionFast.Challenge.submission` and proves `RecursionFast.Challenge.certified`), and
`prover/*.s`. ORG: the organiser's checkout, built, with its package tree, its olean manifest
(`ORG/.lake/rf/manifest.sha256`) and import allowlist (`ORG/.lake/rf/allowlist.txt`) written by
`harness/org-setup.sh` before any entry code ran.

The certificate job (`cert`; deterministic, any machine with the package tree), every Lean step
capped by the season file's `[certificate]` (a breach is the entry's REJECT, except the
kernel's, which leaves the certificate unchecked):
  0. the entry's size caps (`[entry]`: file counts and bytes of the root, `lean/`, `prover/`, any
     one file, `claim.json`), so that every organiser step on entry data is bounded by its input;
  1. render the challenge from the organiser's stub and the claim (the entry supplies no stub);
  2. the source rule on the entry's Lean files (no elaboration-time code); a render or source rule
     past its organiser timeout is the entry's REJECT (their input is the entry's, capped in 0);
  3. the one build: in a fresh tree, in the sandbox, the comparator's targets (the
     challenge and the solution's import closure; entry modules that `Solution` does not import are
     never built), within `build_s`; with `--record-cache`, the outputs of the entry's modules
     that are unchanged since the record are first restored into the tree (`rfh/buildcache.py`:
     never `Challenge`; the result records which), and those the build does not visit are removed;
  4. the comparator on that build (`scripts/bwrap-landrun.sh`; its `lake build` finds it up to
     date): it replays the exported proof of `certified` against the rendered statement in the
     Lean kernel, and in nanoda with `--nanoda` (the result says which kernels ran), within
     `kernel_s`; the build's artifacts must be unchanged by it, so the gate and the badge read the
     artifacts the kernel's exports were made from; the organiser's oleans are checked against the
     manifest before the build and after the badge build (step 6), and the result records the
     manifest's and the allowlist's hashes (`environment`);
  5. the gate (rules 1–8, badge fields V, P, ext) in the sandbox, within `gate_s`;
  6. the badge executable `verify`: its per-entry module rendered from `harness/badge/Verify.lean.in`
     (the solution and the organiser's prebuilt glue `RecursionFast/Badge.lean`, wired by one
     definition) and built in the sandbox in that tree within `badge_s`; it must neither build nor
     change an entry module (the badge's import closure lies inside the verified one) nor, with the
     organiser's build mounted read-only, an organiser artifact (the olean manifest and the hashes
     of the organiser's compiled objects, `org-setup.sh` step 4b, are checked after it), and the
     gate's rule 9 (`--wiring`, within `gate_s`) must find in that module `main := RFBadge.main
     RecursionFast.Challenge.submission` and nothing else. Entry module roots `RFBadge*` are refused.
  Status: `ok` (certified), `provisional` (everything builds and the only failures are an
  incomplete certificate: the comparator's verdict and gate rule 1's `sorryAx`), `reject`. The
  result records each capped step's seconds (`build_s`, `comparator_s`, `gate_s`, `badge_s`) and
  each kernel run's memory peak (`kernel_runs`, sampled while it runs).
  With `--export-build DIR` and status `ok`, the entry modules' build outputs and their manifest
  are written to DIR (`entry_build` in the result; the bot caches them if the result is a record).
  With `--capture-checked-export` and status `ok`, keep the comparator's checked export in WORK
  and record its SHA-256. Use the comparator from `harness/ci/build-kernels.sh --checked-export`
  for this experiment.
The benchmark job (`bench`; the organiser's evaluation machine): `harness/run-benchmark.py` with the badge,
within `PART_S`; a part killed there is judged by its runner's last checkpoint (`part_timeout`).
Verdict: ACCEPT (certificate ok, benchmark pass), PROVISIONAL (certificate provisional, benchmark
pass; never ranked, its numbers marked uncomparable), REJECT (anything else).
"""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
sys.path.insert(0, HERE)
from rfh import buildcache  # noqa: E402
from rfh.evidence import check_binding, core_commit, entry_identity, file_sha256, read_receipt  # noqa: E402
from rfh.sandbox import PeakWatch, Sandbox, kill_unit, memcap, scope_oom  # noqa: E402

TIMEOUT = 300           # an organiser command: render, source rule, manifest check
REASON_CAP = 300        # the bot keeps a reason's first 300 characters: a verdict's reason fits, its verdict first
PART_S = 3840           # the benchmark job (64 min of its 70): the outer bound of its capped steps
                        # and of the runner's own time, `[stream] runner_budget_s` of it in the stream
CHALLENGE_MODULE, SOLUTION_MODULE = "Challenge", "Solution"


class Reject(Exception):
    pass


class HarnessError(Exception):
    """A failure of the organiser's side (toolchain, comparator), not the entry's: verdict ERROR."""


def sh(cmd, cwd=None, env=None, timeout=TIMEOUT, log=None):
    """Run a trusted command (outside the sandbox); its output goes to `log`."""
    with open(log, "ab") if log else open(os.devnull, "wb") as f:
        return subprocess.run(cmd, cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT, timeout=timeout).returncode


def lean_prefix(org):
    return subprocess.run(["lean", "--print-prefix"], cwd=org, capture_output=True, text=True, check=True).stdout.strip()


def packages_dir(org):
    m = json.load(open(os.path.join(org, "lake-manifest.json")))
    return os.path.realpath(os.path.join(org, m.get("packagesDir") or ".lake/packages"))


def entry_modules(entry):
    d = os.path.join(entry, "lean")
    files = sorted(f for f in os.listdir(d) if f.endswith(".lean")) if os.path.isdir(d) else []
    for f in files:
        p = os.path.join(d, f)
        if os.path.islink(p) or not os.path.isfile(p):
            raise Reject(f"lean/{f} is not a regular file")
    if f"{SOLUTION_MODULE}.lean" not in files:
        raise Reject(f"lean/{SOLUTION_MODULE}.lean is missing")
    return files


def entry_caps(entry, caps):
    """The entry root's size caps (`[entry]` of the season): a breach is the entry's REJECT."""
    count, total = {"": 0, "lean": 0, "prover": 0}, {"": 0, "lean": 0, "prover": 0}
    for dp, dns, fns in os.walk(entry):
        for fn in fns:
            q = os.path.join(dp, fn)
            if os.path.islink(q) or not os.path.isfile(q):
                raise Reject(f"{os.path.relpath(q, entry)} is not a regular file")
            n = os.path.getsize(q)
            rel = os.path.relpath(q, entry)
            if n > caps["file_bytes"]:
                raise Reject(f"{rel} has {n} bytes, above the cap file_bytes = {caps['file_bytes']}")
            top = rel.split(os.sep)[0] if os.sep in rel else ""
            for k in {"", top} & set(count):
                count[k], total[k] = count[k] + 1, total[k] + n
    for k, name in (("", ""), ("lean", "lean_"), ("prover", "prover_")):
        where = f"{k}/" if k else "the entry root"
        if count[k] > caps[f"{name}files"]:
            raise Reject(f"{where} holds {count[k]} files, above the cap {name}files = {caps[name + 'files']}")
        if total[k] > caps[f"{name}bytes"]:
            raise Reject(f"{where} holds {total[k]} bytes, above the cap {name}bytes = {caps[name + 'bytes']}")
    c = os.path.join(entry, "claim.json")
    if os.path.isfile(c) and os.path.getsize(c) > caps["claim_bytes"]:
        raise Reject(f"claim.json has {os.path.getsize(c)} bytes, above the cap claim_bytes = {caps['claim_bytes']}")
    return {"files": count[""], "bytes": total[""], "lean_files": count["lean"], "lean_bytes": total["lean"],
            "prover_files": count["prover"], "prover_bytes": total["prover"]}


def mkfresh(t, org, entry, challenge, files):
    """A fresh tree `t`: the rendered challenge, the entry's Lean files, a lakefile and manifest that
    require ORG by path; every module root fresh (no organiser or package module shadowed)."""
    os.makedirs(os.path.join(t, "challenge"))
    os.makedirs(os.path.join(t, "submission"))
    shutil.copy(os.path.join(org, "lean-toolchain"), t)
    shutil.copy(challenge, os.path.join(t, "challenge", f"{CHALLENGE_MODULE}.lean"))
    for f in files:
        shutil.copy(os.path.join(entry, "lean", f), os.path.join(t, "submission", f))
    pk = packages_dir(org)
    dirs = [os.path.join(org, ".lake/build/lib/lean"), os.path.join(lean_prefix(org), "lib/lean")]
    dirs += [os.path.join(pk, p, ".lake/build/lib/lean") for p in os.listdir(pk)]
    mods = [f[:-5] for f in files]
    for r in sorted({m.split(".")[0] for m in mods}):
        if r.startswith("RFBadge"):
            raise Reject(f"module root {r}: roots starting with RFBadge are reserved for the badge")
    for r in sorted({m.split(".")[0] for m in mods + [CHALLENGE_MODULE]}):
        for d in dirs:
            if os.path.isdir(os.path.join(d, r)) or os.path.exists(os.path.join(d, r + ".olean")):
                raise Reject(f"module root {r} exists in {d}")
    q = lambda xs: "[" + ", ".join(json.dumps(x) for x in xs) + "]"  # noqa: E731
    lib = lambda n, src, roots: f'[[lean_lib]]\nname = "{n}"\nsrcDir = "{src}"\nroots = {q(roots)}\n'  # noqa: E731
    with open(os.path.join(t, "lakefile.toml"), "w") as f:
        f.write(f'name = "rfentry"\npackagesDir = {json.dumps(pk)}\n[[require]]\nname = "RecursionFast"\n'
                f'path = {json.dumps(org)}\n' + lib("RFChallenge", "challenge", [CHALLENGE_MODULE])
                + lib("RFSubmission", "submission", mods))
    m = json.load(open(os.path.join(org, "lake-manifest.json")))
    for p in m["packages"]:
        p["inherited"] = True
    m["packages"].insert(0, {"type": "path", "scope": "", "name": "RecursionFast", "manifestFile": "lake-manifest.json",
                             "inherited": False, "dir": org, "configFile": "lakefile.toml"})
    m["name"], m["packagesDir"] = "rfentry", pk
    json.dump(m, open(os.path.join(t, "lake-manifest.json"), "w"), indent=1)


def artifacts(t):
    """sha256 of the build artifacts of the tree `t` (no link or special file allowed)."""
    out = {}
    b = os.path.join(t, ".lake", "build")
    for d in ("lib/lean", "ir"):
        for dp, dns, fns in os.walk(os.path.join(b, d)):
            for fn in fns:
                p = os.path.join(dp, fn)
                if os.path.islink(p) or not os.path.isfile(p):
                    raise Reject(f"build artifact {p} is not a regular file")
                if fn.endswith((".olean", ".olean.server", ".olean.private", ".ir", ".c")):
                    out[os.path.relpath(p, b)] = hashlib.sha256(open(p, "rb").read()).hexdigest()
    return out


class Org:
    """The organiser side: checkout, toolchain, packages, manifest, allowlist, tool binaries."""

    def __init__(self, org):
        self.dir = os.path.abspath(org)
        self.prefix = lean_prefix(self.dir)
        self.packages = packages_dir(self.dir)
        rf = os.path.join(self.dir, ".lake", "rf")
        self.manifest, self.allowlist = os.path.join(rf, "manifest.sha256"), os.path.join(rf, "allowlist.txt")
        self.objects = os.path.join(rf, "objects.sha256")
        self.tools = os.path.join(REPO, "harness", "lean-tools", ".lake", "build", "bin")
        for p in (self.manifest, self.allowlist, self.objects, os.path.join(self.tools, "gate")):
            if not os.path.exists(p):
                raise SystemExit(f"evaluate: {p} missing (run harness/org-setup.sh first)")

    def ro_roots(self, *more):
        """What a sandboxed Lean step may read: the system's /usr, the toolchain, the organiser
        checkout and packages, and `more`."""
        return ("/usr", "/bin", "/lib", "/lib64", "/etc/ld.so.cache", self.prefix, self.dir, self.packages) + more

    def manifest_ok(self, log):
        return sh([sys.executable, "-I", os.path.join(REPO, "scripts", "olean-manifest.py"), "check", "--org", self.dir,
                   self.manifest], log=log) == 0

    def objects_ok(self, log):
        """The organiser's compiled objects (what a badge links) are those `org-setup.sh` hashed."""
        return sh([sys.executable, "-I", os.path.join(REPO, "scripts", "olean-manifest.py"), "objects-check", "--org",
                   self.dir, self.objects], log=log) == 0

    def environment(self):
        """What the certificate was checked against: the organiser's commit and the
        hashes of its olean manifest and import allowlist, which came with the restored cache."""
        sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()  # noqa: E731
        return {"core_commit": core_commit(self.dir), "manifest_sha256": sha(self.manifest),
                "allowlist_sha256": sha(self.allowlist)}


def sandboxed(org, cmd, tree, log, rw=(), mem="12G", env=None, timeout=TIMEOUT, extra=()):
    """Run `cmd` in the sandbox with `tree` visible at its own path (read-only unless in `rw`)."""
    binds = [("ro", tree, tree)] + [("rw", p, p) for p in rw]      # parents first: rw paths lie in the tree
    e = {"PATH": f"{org.prefix}/bin:/usr/bin:/bin", "HOME": tree, "LAKE_NO_CACHE": "1"}
    e.update(env or {})
    with open(log, "ab") as f:
        sb = Sandbox(cmd, binds, mem, env=e, cwd=tree, stdout=f, stderr=subprocess.STDOUT,
                     extra_ro_root=org.ro_roots(*extra))
        try:
            return sb.proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            return "timeout"
        finally:
            sb.kill()


def cert_job(a):
    org = Org(a.org)
    with open(a.season, "rb") as f:
        season_bytes = f.read()
    season = tomllib.loads(season_bytes.decode("utf-8"))
    caps = season["certificate"]
    work = os.path.abspath(a.work)
    os.makedirs(work, exist_ok=False)
    entry = os.path.abspath(a.entry)
    res = {"stage": "certificate", "kernels": [], "reasons": [], "provisional_reasons": [], "caps": caps,
           "season_sha256": hashlib.sha256(season_bytes).hexdigest(), "entry": entry_identity()}
    logs = {k: os.path.join(work, f"{k}.log") for k in ("render", "source-rule", "build", "gate", "badge", "manifest")}
    capture = None
    try:
        # 0. the entry's size caps, before any organiser step reads it
        res["entry_size"] = entry_caps(entry, season["entry"])
        files = entry_modules(entry)
        # 1. the challenge
        challenge = os.path.join(work, f"{CHALLENGE_MODULE}.lean")
        try:
            rc = sh([sys.executable, "-I", os.path.join(HERE, "render-challenge.py"), os.path.join(HERE, "challenge",
                    "Challenge.lean.in"), os.path.join(entry, "claim.json"), challenge], log=logs["render"],
                    timeout=caps["render_s"])
        except subprocess.TimeoutExpired:
            raise Reject(f"the claim did not render within render_s = {caps['render_s']} s (its input is the entry's claim.json)")
        if rc:
            raise Reject("claim does not render: " + open(logs["render"]).read()[-300:])
        res["claim"] = json.load(open(os.path.join(entry, "claim.json")))
        # 2. the source rule
        sr = os.path.join(work, "sr")
        os.makedirs(sr)
        for f in files:
            shutil.copy(os.path.join(entry, "lean", f), sr)
        try:
            rc = sh([sys.executable, "-I", os.path.join(REPO, "scripts", "source-rule.py"), sr], log=logs["source-rule"],
                    timeout=caps["source_rule_s"])
        except subprocess.TimeoutExpired:
            raise Reject(f"the source rule did not finish within source_rule_s = {caps['source_rule_s']} s on the entry's Lean files "
                         f"(capped at lean_bytes = {season['entry']['lean_bytes']})")
        if rc:
            raise Reject("source rule: " + open(logs["source-rule"]).read()[-600:])
        # 3. the one build, in a fresh tree, in the sandbox: exactly the comparator's targets,
        # the challenge and the solution's import closure; an entry module that `Solution` does not
        # import is never built by the harness. The manifest is checked here, on the restored
        # environment, and once more after the badge build, which covers every step in between.
        res["environment"] = org.environment()
        if not org.manifest_ok(logs["manifest"]):
            raise HarnessError("the organiser's build does not match its olean manifest")
        tree = os.path.join(work, "tree")
        mkfresh(tree, org.dir, entry, challenge, files)
        lake = os.path.join(org.prefix, "bin", "lake")
        os.makedirs(os.path.join(tree, ".lake"))
        if a.record_cache:      # the record's outputs of unchanged entry modules (never Challenge)
            res["record_cache"] = buildcache.restore(a.record_cache, tree, files, res["environment"]["core_commit"],
                                                     key=a.record_cache_key, expect=a.record_manifest_sha256)
        t0 = time.monotonic()
        rc = sandboxed(org, [lake, "build", f"+{CHALLENGE_MODULE}", f"+{SOLUTION_MODULE}"], tree, logs["build"],
                       rw=(os.path.join(tree, ".lake"),), timeout=caps["build_s"])
        res["build_s"] = round(time.monotonic() - t0, 1)
        if rc == "timeout":
            raise Reject(f"the solution did not build within build_s = {caps['build_s']} s")
        if rc != 0:
            raise Reject(f"the solution does not build ({rc}): " + open(logs["build"], errors="replace").read()[-400:])
        if res.get("record_cache", {}).get("restored"):     # only Solution's import closure stays
            res["record_cache"]["unused"] = buildcache.prune(tree, res["record_cache"]["restored"])
        built = artifacts(tree)
        # 4. the comparator on that build: its own `lake build` of the two targets finds them up to
        # date, and it exports them and replays the proofs in the kernel
        home = os.environ.get("COMPARATOR_HOME", "")
        cmp_bin = os.path.join(home, ".lake", "build", "bin", "comparator")
        export = os.environ.get("COMPARATOR_LEAN4EXPORT",
                                os.path.join(home, ".lake/packages/lean4export/.lake/build/bin/lean4export"))
        if not (os.access(cmp_bin, os.X_OK) and os.access(export, os.X_OK)):
            raise HarnessError("the comparator or lean4export is missing (scripts/tools.env)")
        env = dict(os.environ, COMPARATOR_LANDRUN=os.path.join(REPO, "scripts", "bwrap-landrun.sh"),
                   COMPARATOR_LEAN4EXPORT=export, RF_LANDRUN_MINIMAL="1",
                   RF_LANDRUN_RO=":".join(org.ro_roots(home, os.path.dirname(export))))
        if getattr(a, "capture_checked_export", False):
            capture = os.path.join(work, "checked-export")
            os.mkdir(capture, mode=0o700)

        def kernel_run(kernel, mem):
            """One comparator run in its own memory-capped scope, within `kernel_s`: `lean`
            checks with the Lean kernel alone; `nanoda` adds nanoda (the comparator then also re-runs
            the Lean kernel). Its outcome: ok, rejected, over budget (the scope was killed for
            memory) or timeout."""
            cfg = {"challenge_module": CHALLENGE_MODULE, "solution_module": SOLUTION_MODULE,
                   "theorem_names": ["RecursionFast.Challenge.certified"],
                   "definition_names": ["RecursionFast.Challenge.submission"],
                   "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "enable_nanoda": kernel == "nanoda"}
            json.dump(cfg, open(os.path.join(tree, f"config-{kernel}.json"), "w"))
            e = dict(env)
            if kernel == "nanoda":
                e["COMPARATOR_NANODA"] = os.environ["COMPARATOR_NANODA"]
                e["RF_LANDRUN_RO"] += ":" + os.path.dirname(os.path.abspath(os.environ["COMPARATOR_NANODA"]))
            unit, log = f"rf-cmp-{kernel}-{os.getpid()}", os.path.join(work, f"comparator-{kernel}.log")
            cmd = ["lake", "env", cmp_bin, f"config-{kernel}.json"]
            if capture:
                cmd.append(os.path.join(capture, f"{kernel}.ndjson"))
            t0 = time.monotonic()
            watch = PeakWatch(unit)     # the peak of a run that ends normally (its scope is then collected)
            try:
                rc = sh(memcap(mem, unit) + cmd, cwd=tree, env=e, log=log, timeout=caps["kernel_s"])
            except subprocess.TimeoutExpired:
                rc = "timeout"
                kill_unit(unit)
            finally:
                seen = watch.stop()
            oom, peak = scope_oom(unit)
            peak = max(filter(None, (peak, seen)), default=None)
            if capture and rc == os.EX_IOERR:
                raise HarnessError(f"the {kernel} comparator accepted but could not write the checked export")
            out = open(log, errors="replace").read()
            outcome = "ok" if rc == 0 else "over budget" if oom else "timeout" if rc == "timeout" else "rejected"
            return {"outcome": outcome, "exit": rc, "seconds": round(time.monotonic() - t0, 1), "cap": mem,
                    "peak_bytes": peak, "tail": out[-1500:]}

        # a run's exit code decides (the comparator runs outside the sandbox; its log also holds
        # the entry's build output, so no substring of it is trusted)
        lean = kernel_run("lean", a.cert_mem)
        res["kernel_runs"] = {"lean": lean}
        res["comparator_s"] = lean["seconds"]
        full = open(os.path.join(work, "comparator-lean.log"), errors="replace").read()
        if lean["outcome"] == "rejected" and f"Building {SOLUTION_MODULE}" not in full:
            # the comparator failed on the organiser's challenge, before it reached the solution (e.g.
            # a lean4export of another Lean: "incompatible header")
            raise HarnessError("the comparator stopped before building the solution: " + lean["tail"][-600:])
        unchecked = lean["outcome"] in ("over budget", "timeout")     # the kernel's budget, not the entry
        budget = lambda r: f"cap {r['cap']}" + (f", peak {r['peak_bytes'] / 2 ** 30:.2f} GiB" if r["peak_bytes"] else "")  # noqa: E731
        res["kernels"] = ["lean"] if lean["outcome"] == "ok" else []
        if lean["outcome"] == "rejected":
            res["provisional_reasons"].append(f"comparator (Lean kernel): exit {lean['exit']}, the certificate does not check")
        elif lean["outcome"] == "over budget":
            res["provisional_reasons"].append(f"the Lean kernel ran over its memory budget ({budget(lean)}): "
                                              "the certificate is unchecked, not refuted")
        elif lean["outcome"] == "timeout":
            res["provisional_reasons"].append(f"the Lean kernel did not finish within kernel_s = {caps['kernel_s']} s: "
                                              "the certificate is unchecked")
        if not a.nanoda:
            res["second_kernel"] = "not run (no --nanoda): checked by the Lean kernel only"
        elif lean["outcome"] != "ok":
            res["second_kernel"] = "not run: the Lean kernel did not accept"
        else:
            nan = kernel_run("nanoda", a.nanoda_mem)
            res["kernel_runs"]["nanoda"] = nan
            if nan["outcome"] == "ok":
                res["kernels"].append("nanoda")
                res["second_kernel"] = "nanoda: accepted"
            elif nan["outcome"] == "rejected":
                res["second_kernel"] = "nanoda: rejected"
                res["provisional_reasons"].append("nanoda rejected the certificate the Lean kernel accepted")
            else:      # over budget or timeout: no second check, the Lean kernel's verdict stands
                res["second_kernel"] = f"nanoda: {nan['outcome']} ({budget(nan)}); checked by the Lean kernel only"
        if capture and res["kernels"]:
            paths = [os.path.join(capture, f"{kernel}.ndjson") for kernel in res["kernels"]]
            try:
                if any(os.path.islink(path) or not os.path.isfile(path) or os.path.getsize(path) == 0 for path in paths):
                    raise HarnessError("a successful comparator did not write its checked export "
                                       "(use build-kernels.sh --checked-export)")
                digests = [file_sha256(path) for path in paths]
                if len(set(digests)) != 1:
                    raise HarnessError("successful comparator runs checked different solution exports")
                os.chmod(paths[0], 0o400)
                for path in paths[1:]:
                    os.unlink(path)
            except OSError as e:
                raise HarnessError(f"could not read the checked export: {e}") from e
        # the binding: the artifacts the kernel's exports were read from are the build's, unchanged
        arts = artifacts(tree)
        diff = sorted(k for k in set(arts) | set(built) if built.get(k) != arts.get(k))
        if diff:
            raise Reject(f"the build changed during the comparator run ({len(diff)} artifacts, e.g. {diff[:3]}): "
                         "the comparator's check is not of this build")
        res["binding"] = (f"one build ({len(arts)} artifacts), read by the comparator, the gate and the badge build"
                          + ("; the kernel did not finish, so the entry stays provisional" if unchecked else ""))
        res["built_modules"] = sorted(k[len("lib/lean/"):-len(".olean")].replace("/", ".") for k in arts
                                      if k.startswith("lib/lean/") and k.endswith(".olean"))
        # 5. the gate, in the sandbox
        lp = subprocess.run([lake, "env", "printenv", "LEAN_PATH"], cwd=tree, capture_output=True, text=True,
                            timeout=TIMEOUT).stdout.strip()
        gate = os.path.join(org.tools, "gate")
        t0 = time.monotonic()
        rc = sandboxed(org, [gate, SOLUTION_MODULE, "RecursionFast.Challenge.certified", "--manifest", org.manifest,
                             "--computable", "RecursionFast.Challenge.submission", "--allowed-imports", org.allowlist,
                             "--badge-root", "RecursionFast.Challenge.submission"],
                       tree, logs["gate"], env={"LEAN_PATH": lp}, extra=(org.tools, os.path.dirname(org.manifest)),
                       timeout=caps["gate_s"])
        res["gate_s"] = round(time.monotonic() - t0, 1)
        if rc == "timeout":
            raise Reject(f"the gate did not finish within gate_s = {caps['gate_s']} s")
        rejects = [l for l in open(logs["gate"], errors="replace").read().splitlines() if l.startswith("gate: REJECT")]
        res["gate"] = rejects or ["PASS"]
        open_cert = ("gate: REJECT closure uses sorryAx", "gate: REJECT non-standard axiom sorryAx")
        hard = [l for l in rejects if l not in open_cert]      # only an open certificate may be provisional
        if hard or (rc != 0 and not rejects):
            raise Reject("gate: " + "; ".join(hard[:5] or [f"exit {rc}"]))
        if rejects:
            res["provisional_reasons"].append("gate rule 1: the certificate's closure uses sorryAx")
        # 6. the badge
        badge = build_badge(org, tree, logs["badge"], caps["badge_s"], res)
        # the badge's import closure lies inside the verified one: its build adds no entry
        # module and changes no verified artifact
        after = {k: v for k, v in artifacts(tree).items() if not badge_artifact(k)}
        moved = sorted(k for k in set(after) | set(arts) if after.get(k) != arts.get(k))
        if moved:
            raise Reject(f"the badge build built or changed entry modules outside the verified closure: {moved[:3]}")
        # rule 9: the per-entry module, elaborated with the entry's instances and notations in scope,
        # holds `main := RFBadge.main RecursionFast.Challenge.submission` and nothing else
        rc = sandboxed(org, [gate, "--wiring", "RFBadgeVerify", "--manifest", org.manifest], tree, logs["badge"],
                       env={"LEAN_PATH": lp}, extra=(org.tools, os.path.dirname(org.manifest)), timeout=caps["gate_s"])
        if rc != 0:
            rejects = [l for l in open(logs["badge"], errors="replace").read().splitlines() if l.startswith("gate: REJECT")]
            raise Reject("the badge's per-entry module (gate rule 9): " + "; ".join(rejects[:3] or [f"exit {rc}"]))
        res["badge_dir"] = badge
        res["badge_sha256"] = {"verify": file_sha256(os.path.join(badge, "verify"))}
        res["status"] = "provisional" if res["provisional_reasons"] else "ok"
        if capture and res["status"] == "ok":
            res["checked_export"] = {"path": paths[0], "sha256": digests[0]}
    except Reject as e:
        res["status"] = "reject"
        res["reasons"].append(str(e))
    except HarnessError as e:
        res["status"] = "error"
        res["reasons"].append(f"harness error: {e}")
    except subprocess.TimeoutExpired as e:      # only an organiser command raises it (entry steps return "timeout")
        res["status"] = "error"
        res["reasons"].append(f"harness error: an organiser command did not finish within {e.timeout} s: "
                              f"{' '.join(map(str, e.cmd))[:200] if e.cmd else ''}")
    if capture and "checked_export" not in res:
        shutil.rmtree(capture)
    if a.export_build and res["status"] == "ok":        # no sandboxed process is alive any more
        try:
            res["entry_build"] = buildcache.export(tree, files, a.export_build, res["environment"]["core_commit"])
        except Exception as e:                          # never the entry's failure: the bot caches nothing
            res["entry_build"] = {"error": str(e)[:300]}
            shutil.rmtree(a.export_build, ignore_errors=True)
    json.dump(res, open(a.out, "w"), indent=1)
    print(f"certificate: {res['status']} {res['reasons'] or res['provisional_reasons']}")
    return res


def badge_artifact(k):
    """`k` (`lib/lean/…` or `ir/…`, `artifacts`) is an artifact of the badge's per-entry module
    `RFBadgeVerify`, which the badge build adds (entry roots `RFBadge*` are refused, `mkfresh`)."""
    rel = k[len("lib/lean/"):] if k.startswith("lib/lean/") else k[len("ir/"):] if k.startswith("ir/") else None
    return rel is not None and "/" not in rel and rel.split(".", 1)[0] == "RFBadgeVerify"


def build_badge(org, tree, log, timeout, res):
    """Render the badge executable `verify`'s per-entry module into `tree`
    (`harness/badge/Verify.lean.in`: the solution module and the organiser's prebuilt glue
    `RecursionFast.Badge`, wired by one definition) and build it in the sandbox within `timeout`,
    recording its duration as `res["badge_s"]`; returns the directory holding `verify`. (The caller
    then runs the gate's rule 9 on that module.)"""
    bdir = os.path.join(tree, "badge")
    os.makedirs(bdir)
    src = open(os.path.join(HERE, "badge", "Verify.lean.in")).read().replace("{{solution_module}}", SOLUTION_MODULE)
    open(os.path.join(bdir, "RFBadgeVerify.lean"), "w").write(src)
    with open(os.path.join(tree, "lakefile.toml"), "a") as f:
        f.write('\n[[lean_exe]]\nname = "verify"\nsrcDir = "badge"\nroot = "RFBadgeVerify"\n')
    # An executable links the compiled object of every module it imports. `org-setup.sh` built those
    # of the organiser's closure (the organiser's own, the glue's included, hashed in its step 4b),
    # so the organiser's build directory stays read-only here; the objects of other modules an entry
    # imports are compiled here, into the package tree, so its build directories are writable for
    # this step. No entry code runs in it (the entry's modules are loaded, not elaborated; gate rule
    # 3 excludes load-time code), and the olean manifest and the objects' hashes are checked
    # afterwards.
    rw = [os.path.join(tree, ".lake")]
    rw += [os.path.join(org.packages, p, ".lake") for p in sorted(os.listdir(org.packages))
           if os.path.isdir(os.path.join(org.packages, p, ".lake"))]
    t0 = time.monotonic()
    rc = sandboxed(org, [os.path.join(org.prefix, "bin", "lake"), "build", "verify"], tree, log,
                   rw=tuple(rw), timeout=timeout)
    res["badge_s"] = round(time.monotonic() - t0, 1)
    if rc == "timeout":
        raise Reject(f"the badge did not build within badge_s = {timeout} s")
    if rc != 0:
        raise Reject(f"badge build failed ({rc}): " + open(log, errors="replace").read()[-400:])
    if not org.manifest_ok(log):
        raise Reject("organiser .olean changed during the build, the comparator, the gate or the badge build")
    if not org.objects_ok(log):
        raise Reject("the organiser's compiled objects (what the badge links) are not those org-setup.sh hashed")
    out = os.path.join(os.path.dirname(tree), "badge")
    os.makedirs(out)
    shutil.copy(os.path.join(tree, ".lake", "build", "bin", "verify"), out)
    return out


def part_timeout(res, stream_s, runner_budget_s, now, now_monotonic=None):
    """A benchmark part killed at `PART_S`, judged from its runner's last checkpoint `res` (None if
    unreadable) at the epoch time `now` (and `now_monotonic`, `time.monotonic()` then, preferred:
    `CLOCK_MONOTONIC` is machine-wide, so the runner's reading and this process's agree; the epoch
    time `at` is the fallback): (benchmark, reject_stage, organiser_error, reason), the reason at
    most `REASON_CAP` characters with its verdict first.

    Before the prover's build: the organiser's (an unnamed harness error). During the prover's
    build or setup (each capped by the season, `build_s`, `setup_s`): the entry's REJECT at `prover`.
    From the calibration on, the stream's clock as last checkpointed (`stream_clock`,
    `rfh.bench.Bench.tick`) is brought up to the kill: if an entry process was in flight
    (`entry_running`: a request's prover between its spawn and its death, a badge process between
    its release and its end), the time since the reading is the entry's up to that process's own
    bound (`entry_bound_s`: its caps and the kill's grace) and the runner's beyond it; else all of
    it is the runner's. The part is the entry's REJECT (`stream-cap`) only when the entry's own time
    is what overran: its clock past `stream_s` with the runner's overhead within `runner_budget_s`.
    Otherwise (no clock: the calibration, or the stream before its first reading; the runner's
    overhead past its budget; the entry's clock within `stream_s`) the organiser's ERROR named
    `overhead`, which never counts against the author (AGENTS.md §8, §9)."""
    stage = str((res or {}).get("stage") or "organiser setup")[:40]
    head = f"the benchmark part exceeded PART_S = {PART_S} s during `{stage}`"
    if stage == "organiser setup":
        return "error", None, None, ("harness ERROR: " + head)[:REASON_CAP]
    if stage in ("prover build", "prover setup"):
        return "fail", "prover", None, ("REJECT at `prover`: " + head)[:REASON_CAP]
    c = res.get("stream_clock")
    num = lambda k: c.get(k) if isinstance(c, dict) and type(c.get(k)) in (int, float) else None  # noqa: E731
    if None in (num("entry_s"), num("wall_s"), num("at")):
        return "error", None, "overhead", (f"organiser ERROR `overhead`: {head}, with no reading of the stream's "
                                           "clock (no entry time counted)")[:REASON_CAP]
    if now_monotonic is not None and num("at_monotonic") is not None:
        since = max(0.0, now_monotonic - c["at_monotonic"])
    else:
        since = max(0.0, now - c["at"])
    running, bound = c.get("entry_running") is True, num("entry_bound_s")
    inflight = (min(since, max(0.0, bound)) if bound is not None else since) if running else 0.0
    entry_s = c["entry_s"] + inflight
    overhead = c["wall_s"] + since - entry_s
    figs = (f"entry {entry_s:.1f} s of stream_s = {stream_s} s, runner {overhead:.1f} s of runner_budget_s = "
            f"{runner_budget_s} s ({since:.1f} s since the last reading, {inflight:.1f} s of it the entry's)")
    if overhead > runner_budget_s:
        why = f"organiser ERROR `overhead`: the runner's own time ran past its budget; {head}: {figs}"
        return "error", None, "overhead", why[:REASON_CAP]
    if entry_s <= stream_s:
        why = f"organiser ERROR `overhead`: the entry's clock is within stream_s; {head}: {figs}"
        return "error", None, "overhead", why[:REASON_CAP]
    why = f"REJECT at `stream-cap`: the entry's own time overran stream_s; {head}: {figs}"
    return "fail", "stream-cap", None, why[:REASON_CAP]


def bench_job(a, cert):
    cert = cert if isinstance(cert, dict) else {}
    status = cert.get("status")
    badge = getattr(a, "badge_dir", None) or cert.get("badge_dir")
    evidence = {k: cert.get(k) for k in ("badge_sha256", "season_sha256", "environment", "entry")}
    if status not in ("ok", "provisional"):
        evidence["badge_sha256"] = None
    badge = badge if isinstance(badge, str) and "\0" not in badge else ""
    cmd = [sys.executable, "-I", os.path.join(HERE, "run-benchmark.py"), "--season", a.season, "--entry", a.entry,
           "--badge", badge, "--certificate-evidence", json.dumps(evidence),
           "--service", a.service, "--bench", a.bench, "--work", a.work, "--out", a.out]
    if status == "provisional":
        cmd.append("--provisional")
    if a.parts:
        cmd += ["--parts", a.parts]
    # every step the entry controls is capped inside (season file); this bounds the organiser's own
    # steps, so that a part ends inside its job (the benchmark job's 70 minutes)
    try:
        subprocess.run(cmd, timeout=PART_S)
        res = read_receipt(a.out)
        if not isinstance(res, dict):
            res = {"benchmark": "error", "stage": "done", "organiser_error": "malformed",
                   "parts": (a.parts or "calibrate,stream").split(","),
                   "reasons": ["organiser ERROR: the benchmark did not write a result object"]}
        if res.get("stage") != "done":
            # the runner ended before it wrote its result (its last checkpoint says `incomplete`):
            # never a pass; the runner's failure, a harness error (review R3 H3)
            res["benchmark"] = "error"
            res.setdefault("reasons", []).append(
                f"harness error: the runner ended without completing its result (its last checkpoint: "
                f"`{res.get('stage')}`)")
        if res.get("benchmark") == "pass":
            try:
                check_binding(cert, res, file_sha256(a.season), expected_core=os.environ.get("RF_HARNESS_COMMIT"),
                              expected_entry=entry_identity())
            except ValueError as e:
                res["benchmark"], res["organiser_error"] = "error", "malformed"
                res.setdefault("reasons", []).append(f"organiser ERROR: the benchmark binding is malformed ({e})")
                res.pop("score", None)
    except subprocess.TimeoutExpired:
        # the part ran past its bound: whose time did it is read from the runner's last checkpoint
        # (`part_timeout`): the prover's build or setup, or the entry's clock past `stream_s` with
        # the runner's overhead within `[stream] runner_budget_s`, is the entry's REJECT; anything
        # else (the runner's own time, about 8–11 min of scrubs and copies in a stream at the
        # season's caps, past its budget, or the entry's clock within `stream_s`) is the organiser's
        # ERROR `overhead`, never the entry's (AGENTS.md §9)
        now, now_mono = time.time(), time.monotonic()
        try:
            res = json.load(open(a.out))
        except (OSError, ValueError):
            res = {"stage": "organiser setup", "reasons": []}
        st = tomllib.load(open(a.season, "rb"))["stream"]
        bm, rs, kind, why = part_timeout(res, st["stream_s"], st["runner_budget_s"], now, now_mono)
        res["benchmark"] = bm
        if rs:
            res["reject_stage"] = rs
        if kind:
            res["organiser_error"] = kind
        res.setdefault("reasons", []).append(why)
    res["certificate"] = {k: cert.get(k) for k in ("status", "reasons", "provisional_reasons", "kernels", "second_kernel",
                                                   "kernel_runs", "binding", "gate", "badge_sha256", "claim",
                                                   "built_modules", "environment", "record_cache", "entry_build",
                                                   "season_sha256", "entry")}
    ok = res["benchmark"] == "pass"
    res["verdict"] = (("ACCEPT" if status == "ok" else "PROVISIONAL") if ok and status != "reject"
                      else "ERROR" if res.get("benchmark") == "error" else "REJECT")     # the organiser's, never the entry's
    res["comparable"] = res["verdict"] == "ACCEPT" and not (res.get("stream") or {}).get("truncated")
    if res["verdict"] == "REJECT":      # where it was rejected (AGENTS.md §7); the certificate's first
        res["reject_stage"] = "certificate" if status == "reject" else res.get("reject_stage")
    else:
        res.pop("reject_stage", None)
    json.dump(res, open(a.out, "w"), indent=1)
    print(f"VERDICT: {res['verdict']}")
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["cert", "bench", "all"])
    ap.add_argument("--entry")
    ap.add_argument("--org")
    ap.add_argument("--work")
    ap.add_argument("--out", required=True)
    ap.add_argument("--cert")
    ap.add_argument("--badge-dir", help="location of the downloaded badge in bench mode")
    ap.add_argument("--nanoda", action="store_true")
    ap.add_argument("--cert-mem", default="14G", help="memory cap of the comparator run with the Lean kernel")
    ap.add_argument("--nanoda-mem", default="14G", help="memory cap of the comparator run with nanoda")
    ap.add_argument("--season", default=os.path.join(HERE, "season.toml"))
    ap.add_argument("--service", default=os.path.join(REPO, "service", "target", "release", "rf-oracle"))
    ap.add_argument("--bench", default=os.path.join(REPO, "service", "target", "release", "rf-bench"))
    ap.add_argument("--parts")
    ap.add_argument("--record-cache", help="a restored record build (rfh/buildcache.py) to seed the build tree from")
    ap.add_argument("--record-cache-key", help="its cache key, recorded in the result")
    ap.add_argument("--record-manifest-sha256", help="the attested record's entry_build.manifest_sha256: "
                    "a cache with another manifest is not restored")
    ap.add_argument("--export-build", help="with status ok, write the entry modules' build outputs here")
    ap.add_argument("--capture-checked-export", action="store_true",
                    help="with status ok, retain the comparator's checked solution export in --work")
    a = ap.parse_args()
    if not (a.entry and a.work):
        ap.error("--entry and --work are required")
    if a.mode == "bench":
        if not a.cert:
            ap.error("bench mode needs --cert")
        res = bench_job(a, read_receipt(a.cert))
    else:
        out, work = a.out, a.work
        a.out, a.work = (out if a.mode == "cert" else out + ".cert.json"), (work if a.mode == "cert" else work + "/cert")
        if a.mode == "all":
            os.makedirs(work)
        cert = cert_job(a)
        if a.mode == "cert":
            return {"ok": 0, "provisional": 0, "reject": 1}.get(cert["status"], 2)
        a.out, a.work = out, work + "/bench"
        if cert["status"] in ("reject", "error"):
            verdict = "REJECT" if cert["status"] == "reject" else "ERROR"
            res = {"verdict": verdict, "comparable": False, "certificate": cert,
                   **({"reject_stage": "certificate"} if verdict == "REJECT" else {})}
            json.dump(res, open(out, "w"), indent=1)
            print(f"VERDICT: {verdict}")
            return 1 if verdict == "REJECT" else 2
        res = bench_job(a, cert)
    return 0 if res["verdict"] in ("ACCEPT", "PROVISIONAL") else 1


if __name__ == "__main__":
    sys.exit(main())
