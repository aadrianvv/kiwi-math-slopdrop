"""Fresh strict replay of the one-arm and diameter theorem with the pinned provider already built."""
from pathlib import Path
import hashlib
import json
import os
import subprocess

packet = Path(__file__).resolve().parent
formalization = packet.parent.parent
repo = formalization.parent
tau = Path(os.environ["TAU_STAGE"]).resolve()
manifest = json.loads((packet / "manifest.json").read_text())


def verify(path, digest):
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Unexpected source: {path}")


provider = tau / "source-manifest.json"
verify(provider, manifest["donorManifest"])
donor = json.loads(provider.read_text())
assert donor["rev"] == manifest["donorRevision"]
for name, record in donor["modules"].items():
    path = tau / (name.replace(".", "/") + ".lean")
    verify(path, record["sha256"])
    if not path.with_suffix(".olean").is_file():
        raise SystemExit(f"First build the pinned dependency: {name}")
for record in manifest["buildOrder"]:
    verify(repo / record["path"], record["sha256"])

out = tau / "r398-replay"
out.mkdir(exist_ok=False)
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
    subprocess.run([*opts, "-o", str(target), str(rel)], cwd=root, check=True)
    print("OK", record["module"], flush=True)
subprocess.run([*opts, "audit.lean"], cwd=packet, check=True)
