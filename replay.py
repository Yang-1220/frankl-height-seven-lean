#!/usr/bin/env python3
"""Clean Lean replay. Standard library only, no network or cached project objects."""
from __future__ import annotations

import concurrent.futures as cf
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
ENDPOINT = "FranklHeightSeven"
COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FINAL_CHECKS = {"FranklHeightSeven." + n for n in
                ("impossible_model", "strict_majority", "predicate_majority")}
BUILTINS = {"Init", "Std"}

def check(value, why):
    if not value:
        raise RuntimeError(why)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")

def imports(data):
    txt = data.decode("utf8")
    got = []
    for line in txt.splitlines():
        if re.match(r"^\s*(?:(?:public|private|meta)\s+)*import\b", line):
            match = re.fullmatch(r"import ([A-Za-z][A-Za-z0-9_]*)", line)
            check(match, "Unsupported import syntax: " + line)
            got.append(match[1])
    return got

def corpus():
    raw = (ROOT / "manifest.json").read_bytes()
    d = json.loads(raw)
    check(d["lean_commit"] == COMMIT and d["endpoint"] == ENDPOINT, "Wrong manifest header")
    modules = d["modules"]
    check(ENDPOINT in modules, "No endpoint")
    text = {}
    project = {}
    for name, source in sorted(modules.items()):
        check(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name), "Invalid module name")
        path = ("" if name == ENDPOINT else "src/") + name + ".lean"
        check(path == source["file"], "Filename mismatch: " + name)
        code = (ROOT / path).read_bytes()
        check(sha(code) == source["sha256"], "Source hash mismatch: " + name)
        actual = imports(code)
        check(actual == source["imports"], "Import mismatch: " + name)
        local = set(actual) - BUILTINS
        check(local <= set(modules), "Missing imports: " + str(local - set(modules)))
        txt = code.decode("utf8")
        # An auxiliary source hygiene guard. Kernel checking and the printed
        # theorem dependencies, not this lexical guard, are the proof checks.
        forbidden = r"\b(?:sorry|admit|native_decide|ofReduceBool|sorryAx|unsafe|implemented_by)\b|^\s*(?:axiom|opaque|extern|run_tac|elab|macro)\b"
        check(not re.search(forbidden, txt, re.M), "Disallowed source token: " + name)
        project[name] = local
        text[name] = code
    available = {p.name for p in (ROOT / "src").glob("*.lean")}
    check(available == {n + ".lean" for n in text if n != ENDPOINT}, "Unlisted project source")
    seen, active = set(), set()
    def walk(n):
        check(n not in active, "Import cycle at " + n)
        if n in seen:
            return
        active.add(n)
        for k in sorted(project[n]):
            walk(k)
        active.remove(n)
        seen.add(n)
    walk(ENDPOINT)
    check(seen == set(project), "Unreachable files: " + str(set(project) - seen))
    return text, project, sha(raw)

def audit_output(name, output, body):
    check(not re.search(r"\b(?:sorryAx|admitAx|native_decide|ofReduceBool)\b", output),
          "Disallowed proof dependency in " + name)
    check(not re.search(r"(?:^|:\d+:\d+: )(?:warning|error)(?:\(|:)", output, re.M | re.I),
          "Lean reported an issue in " + name)
    reports = {}
    for match in re.finditer(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", output, re.M):
        vals = {("Classical.choice" if v.strip() == "choice" else v.strip())
                for v in (match[2] or "").split(",") if v.strip()}
        check(vals <= ALLOWED, "Unexpected axioms for " + match[1] + ": " + repr(vals))
        reports[match[1]] = vals
    expected = len(re.findall(r"^#print axioms\s", body.decode("utf8"), re.M))
    check(len(reports) == expected, f"Expected {expected} distinct axiom reports in {name}, received {len(reports)}")
    if name == ENDPOINT:
        for theorem in FINAL_CHECKS:
            check(reports.get(theorem) == ALLOWED, "Missing or changed final axiom report: " + theorem)
    return len(reports)

def main():
    start = time.monotonic()
    print("UTC", utc(), flush=True)
    text, deps, digest = corpus()
    jobs = int(os.environ.get("JOBS", "4"))
    check(1 <= jobs <= 16, "Expected 1 to 16 parallel jobs")
    command = shutil.which(os.environ.get("LEAN", "lean"))
    check(command is not None, "Set LEAN to the Lean 4.36.0 executable")
    lean = os.path.abspath(command)
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version)
    check("version 4.36.0," in version and COMMIT in version, "Wrong Lean release")
    print("Manifest SHA256", digest)
    print("Verified source SHA256 and direct imports for", len(text), "modules")
    print("Clean workspace: no project oleans, LEAN_PATH is this directory only. JOBS =", jobs, flush=True)
    with tempfile.TemporaryDirectory(prefix="h7-clean-") as tmp:
        cwd = Path(tmp)
        env = os.environ.copy()
        env.update(LEAN_PATH=tmp)
        env.pop("LEAN_SRC_PATH", None)
        for n, data in sorted(text.items()):
            (cwd / (n + ".lean")).write_bytes(data)
        def run(n):
            args = ["-j1", "-DwarningAsError=true", "-o", n + ".olean", n + ".lean"]
            proc = subprocess.run([lean, *args], cwd=tmp, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            return proc.returncode, proc.stdout
        # Launch the expensive, independent kernel certificates as soon
        # as their own imports finish. No source file can be skipped.
        special = {"H7TraceCore", "H7TraceCert0", "H7TraceCert1", "H7TraceCert2", "H7TraceCert3"}
        left, done, live = set(text), set(), {}
        reports = 0
        with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
            while left or live:
                ready = sorted((n for n in left if deps[n] <= done), key=lambda n:(n not in special, n))
                for n in ready[:jobs - len(live)]:
                    print(f"{utc()} START lean -j1 -DwarningAsError=true -o {n}.olean {n}.lean", flush=True)
                    live[pool.submit(run,n)] = n
                    left.remove(n)
                check(live, "No build progress")
                ended, _ = cf.wait(live, return_when=cf.FIRST_COMPLETED)
                for future in sorted(ended, key=lambda job: live[job]):
                    n = live.pop(future)
                    rc, out = future.result()
                    print(f"{sha(text[n])}  {n}.lean")
                    print(out, end="" if not out or out.endswith("\n") else "\n", flush=True)
                    check(rc == 0, f"Lean failed for {n} with exit {rc}")
                    check((cwd / (n + ".olean")).is_file(), "Missing .olean for " + n)
                    reports += audit_output(n, out, text[n])
                    done.add(n)
                    print(f"{utc()} PASS {n} ({len(done)}/{len(text)})", flush=True)
        check(done == set(text), "Incomplete replay")
    print("UTC", utc(), "elapsed", round(time.monotonic() - start, 2), "seconds")
    print(f"CLEAN REPLAY EXIT 0 ({len(text)} modules; {reports} axiom reports; final statements verified)")

if __name__ == "__main__":
    main()
