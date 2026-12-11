#!/usr/bin/env python3
"""Replay the actual West diagonal from the pinned Lake environment.

This is a convenience runner, not a certificate verifier. Lean itself
checks every theorem and arithmetic certificate. Up to two Lean processes
run at once, each single-threaded, to keep peak memory reproducible.
"""
import concurrent.futures as cf
import os
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
target = "KiwiLean.Wave56_7Full"
deps: dict[str, set[str]] = {}
jobs = max(1, min(2, int(os.environ.get("KIWI_WEST_JOBS", "2"))))

def visit(name):
    if name in deps or not name.startswith("KiwiLean."):
        return
    path = root.joinpath(*name.split(".")).with_suffix(".lean")
    text = path.read_text(encoding="utf-8")
    imports = set(re.findall(r"(?m)^(?:(?:public|private|meta) )*import (KiwiLean\.[\w.]+)\s*$", text))
    deps[name] = imports
    for dep in sorted(imports):
        visit(dep)

visit(target)
with tempfile.TemporaryDirectory(prefix="kiwi-west56-7-") as tmp:
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (tmp, env.get("LEAN_PATH", ""))))
    logs = []

    def build(name):
        rel = Path(*name.split("."))
        output = Path(tmp) / rel.with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        args = ["lean", "-j1", "-DwarningAsError=true", "--root=.",
                "-o", str(output), str(rel.with_suffix(".lean"))]
        p = subprocess.run(args, cwd=root, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
        return name, p.returncode, p.stdout

    ready, queued, pending = set(), set(), {}
    with cf.ThreadPoolExecutor(max_workers=jobs) as ex:
        while target not in ready:
            for name in sorted(deps):
                if len(pending) >= jobs:
                    break
                if name not in queued and deps[name] <= ready:
                    queued.add(name)
                    pending[ex.submit(build, name)] = name
            if not pending:
                raise SystemExit(f"No progress possible: {sorted(set(deps) - ready)}")
            done, _ = cf.wait(pending, return_when=cf.FIRST_COMPLETED)
            for future in done:
                name, rc, log = future.result()
                pending.pop(future)
                print(f"{len(ready)+1}/{len(deps)} {name}", flush=True)
                if log:
                    print(log, end="", flush=True)
                if rc:
                    raise SystemExit(f"Lean rejected {name} (exit {rc})")
                ready.add(name)
                logs.append(log)

    out = "\n".join(logs)
    reports = re.findall(r"depends on axioms:\s*\[([^]]*)\]", out)
    for name in ("westFiniteCheck_verified", "tallyPrefixSum_certificate",
                 "zhangKitaevFormula_verified", "west_diagonal_verified"):
        if f"'KiwiLean.Wave56_7.{name}' depends on axioms:" not in out:
            raise SystemExit(f"Missing axiom report for {name}")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for report in reports:
        actual = {word.strip() for word in report.split(",") if word.strip()}
        if not actual <= allowed:
            raise SystemExit(f"Unexpected dependencies: {actual - allowed}")
    print(f"{len(deps)} modules passed; {len(reports)} reports have only standard axioms")
