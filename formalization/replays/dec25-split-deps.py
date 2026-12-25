"""List the exact resident imports and check the reconstructed Saxl sources."""
from pathlib import Path
import hashlib
import json
import re
import sys

sources = Path(sys.argv[1])
manifest = Path("optional/s0047-split-square/S0047-PARTIAL-CLOSURE.json")
hashes = {row["module"]: row["source_sha256"]
          for row in json.loads(manifest.read_text())["modules"]}
seen = set()

def visit(name):
    if name in seen:
        return
    seen.add(name)
    rel = Path(name.replace(".", "/") + ".lean")
    if name.startswith("OAI."):
        src = sources / rel
        if hashlib.sha256(src.read_bytes()).hexdigest() != hashes[name]:
            raise SystemExit(f"Unrecognized Saxl source {name}")
    elif name.startswith("KiwiLean."):
        src = rel
    else:
        return
    for dep in re.findall(r"^(?:public )?import (\S+)", src.read_text(), re.M):
        visit(dep)
    print(name)

for target in sys.argv[2:]:
    visit(target)
