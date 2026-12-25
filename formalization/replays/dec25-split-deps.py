"""List the exact resident imports and check the reconstructed Saxl sources."""
from pathlib import Path
import argparse
import hashlib
import json
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("saxl", type=Path)
parser.add_argument("--tauceti", type=Path)
parser.add_argument("targets", nargs="+")
args = parser.parse_args()
tau = {}
for pin in ("TAUCETI-PORT", "TAUCETI-LR-PORT"):
    data = json.loads(Path(f"optional/s0047-finite-work/{pin}.json").read_text())
    tau.update({path: entry["ported"] for path, entry in data["files"].items()})

hashes = {}
for pin in ("SAXL-PORT", "CONTRACTION-PORT"):
    data = json.loads(Path(f"optional/s0047-split-square/{pin}.json").read_text())
    for row in data["files"]:
        name = row["path"].removesuffix(".lean").replace("/", ".")
        hashes[name] = row["ported_sha256"]
seen = set()

def visit(name):
    if name in seen:
        return
    seen.add(name)
    rel = Path(name.replace(".", "/") + ".lean")
    if name.startswith("OAI."):
        src = args.saxl / rel
        if hashlib.sha256(src.read_bytes()).hexdigest() != hashes[name]:
            raise SystemExit(f"Unrecognized Saxl source {name}")
    elif name.startswith("TauCeti."):
        if args.tauceti is None:
            raise SystemExit("Pass --tauceti with the reconstructed TauCeti sources")
        src = args.tauceti / rel
        if hashlib.sha256(src.read_bytes()).hexdigest() != tau[str(rel)]:
            raise SystemExit(f"Unrecognized TauCeti source {name}")
    elif name.startswith("KiwiLean."):
        src = rel
    else:
        return
    for dep in re.findall(r"^(?:public )?import (\S+)", src.read_text(), re.M):
        visit(dep)
    print(name)

for target in args.targets:
    visit(target)
