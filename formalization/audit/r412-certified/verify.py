#!/usr/bin/env python3
"""Replay only the fixed-host theorem and its listed local Lean dependencies.

Run from any working directory with the project's locked external packages and
compiled mathlib available. The fresh output directory prevents a preexisting
KiwiLean object from supplying a listed dependency.
"""
from pathlib import Path
import gzip, hashlib, json, os, re, subprocess, sys, tempfile

here = Path(__file__).resolve().parent
project = here.parents[1]
manifest = json.loads(gzip.decompress((here / "closure.json.gz").read_bytes()))
module = manifest["endpoint"]
rows = manifest["source_closure"]
required = {"every_connected_graph", "fixed_host_bit_time_approximation",
            "arbitrary_encoded_input"}
allowed = {"propext", "Classical.choice", "Quot.sound"}

def call(args, **kw):
    return subprocess.run(args, cwd=project, check=True, text=True, **kw)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def verify():
    if sys.argv[1:] not in ([], ["--sources-only"]):
        raise SystemExit("usage: verify.py [--sources-only]")
    by_name = {r["module"]: r for r in rows}
    assert len(by_name) == len(rows) and module in by_name
    todo, seen = [], set()
    def visit(name):
        if name in seen:
            return
        seen.add(name)
        r = by_name[name]
        rel = Path(*name.split(".")).with_suffix(".lean")
        assert r["path"] == "formalization/" + str(rel)
        raw = (project / rel).read_bytes()
        assert digest(raw) == r["source_sha256"], rel
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        assert blob == r["git_blob"], rel
        assert r["strict_receipt"] == "strict-source-object" and r["dependency_receipt"] == "exact", rel
        direct = {}
        for line in raw.decode().splitlines():
            m = re.match(r"^(?:(?:public|private|meta) )?import (.*)", line)
            if not m:
                continue
            for dep in m.group(1).split():
                if dep.startswith(("--", "/-")):
                    break
                fp = project / Path(*dep.split(".")).with_suffix(".lean")
                if fp.is_file() or dep.startswith("KiwiLean."):
                    assert dep in by_name, (name, dep)
                    direct[dep] = by_name[dep]["olean_sha256"]
                    visit(dep)
        assert direct == r["local_import_objects"], (name, "archived dependency object mismatch")
        todo.append((name, rel))
    visit(module)
    assert seen == set(by_name)
    assert sum(len(row["local_import_objects"]) for row in rows) == manifest["local_import_edges"]
    assert digest((project / "lake-manifest.json").read_bytes()) == manifest["lake_manifest_sha256"]
    assert (project / "lean-toolchain").read_text().strip() == manifest["lean_toolchain"]
    locked = json.loads((project / "lake-manifest.json").read_text())
    assert any(p.get("name") == "mathlib" and p.get("rev") == manifest["mathlib"]
               for p in locked["packages"]), "unexpected mathlib revision"
    recorded = (here / "endpoint.log").read_text()
    archived = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", recorded, re.S)
    assert {name.split(".")[-1] for name, _ in archived} == required
    assert all({x.strip() for x in ax.split(",") if x.strip()} <= allowed for _, ax in archived)
    if sys.argv[1:] == ["--sources-only"]:
        print(f"Verified sources, pinned toolchain and dependency graph: {len(rows)} modules; "
              f"{manifest['local_import_edges']} import edges (no native replay requested).")
        return
    assert "4.35.0" in call(["lake", "env", "lean", "--version"], capture_output=True).stdout
    env = os.environ.copy()
    lean = call(["lake", "env", "which", "lean"], capture_output=True).stdout.strip()
    base = call(["lake", "env", "printenv", "LEAN_PATH"], capture_output=True).stdout.strip()
    with tempfile.TemporaryDirectory(prefix="kiwi-r412-") as work:
        env["LEAN_PATH"] = work + os.pathsep + base
        for i, (name, rel) in enumerate(todo, 1):
            dest = Path(work) / rel.with_suffix(".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            cp = subprocess.run([lean, "-j1", "-DwarningAsError=true", "--error=hasSorry",
                                 "-o", str(dest), str(rel)], cwd=project, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if cp.returncode or not dest.is_file() or "sorryAx" in cp.stdout:
                sys.stderr.write(cp.stdout)
                raise SystemExit(f"strict check failed: {name}")
            audits = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", cp.stdout, re.S)
            for theorem, ax in audits:
                assert set(x.strip() for x in ax.split(",") if x.strip()) <= allowed, theorem
            if name == module:
                assert {n.split(".")[-1] for n, _ in audits} == required
            print(f"[{i}/{len(todo)}] {name}", flush=True)

if __name__ == "__main__":
    verify()
