"""Extend the sharp critical R404 proof tree by the multi-arm bootstrap."""
from pathlib import Path
import hashlib
import json
import os
import subprocess

packet = Path(__file__).resolve().parent
formalization = packet.parent.parent
repo = formalization.parent
tau = Path(os.environ["TAU_STAGE"]).resolve()
manifest = json.loads((packet / "bootstrap-manifest.json").read_text())
base = packet / "critical-manifest.json"
prior = tau / "r404-critical-replay"
out = tau / "r404-bootstrap-replay"


def verify(path, digest):
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Unexpected source: {path}")


verify(base, manifest["baseManifest"])
critical = json.loads(base.read_text())
foundation = packet.parent / "r398" / "manifest.json"
verify(foundation, critical["baseManifest"])
r398 = json.loads(foundation.read_text())
inherited = r398["buildOrder"] + critical["buildOrder"]
provider = tau / "source-manifest.json"
verify(provider, r398["donorManifest"])
for name, record in json.loads(provider.read_text())["modules"].items():
    path = tau / (name.replace(".", "/") + ".lean")
    verify(path, record["sha256"])
    if not path.with_suffix(".olean").is_file():
        raise SystemExit(f"Build the pinned provider first: {name}")
for record in inherited + manifest["buildOrder"]:
    verify(repo / record["path"], record["sha256"])

out.mkdir(exist_ok=False)
for record in inherited:
    rel = Path(record["module"].replace(".", "/") + ".olean")
    if not (prior / rel).is_file():
        raise SystemExit(f"Run check-critical.py first: {rel}")
    (out / rel).parent.mkdir(parents=True, exist_ok=True)
    for ext in (".olean", ".olean.private", ".olean.server", ".ir"):
        source = prior / rel.with_suffix(ext)
        if source.is_file():
            (out / rel.with_suffix(ext)).symlink_to(source)

os.environ["LEAN_PATH"] = f"{out}:{tau}:" + os.environ["LEAN_PATH"]
os.environ["LEAN_NUM_THREADS"] = "1"
opts = ["lean", "-j1", "-M5600", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
        "-DmaxSynthPendingDepth=3", "-DwarningAsError=true", "--error=hasSorry"]
for record in manifest["buildOrder"]:
    path = repo / record["path"]
    root = packet if path.is_relative_to(packet) else formalization
    rel = path.relative_to(root)
    target = out / rel.with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists() or target.is_symlink():
        raise SystemExit(f"Repeated module: {rel}")
    subprocess.run([*opts, "-o", str(target), str(rel)], cwd=root, check=True)
    print("OK", record["module"], flush=True)
subprocess.run([*opts, "audit-bootstrap.lean"], cwd=packet, check=True)
