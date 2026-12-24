#!/usr/bin/env bash
# Build the P6b import closure and audit the headline declarations.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.P6b.Full
lake env lean -DwarningAsError=true KiwiLean/P6b/Full.lean | tee "$log"
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

source = Path("KiwiLean/P6b/Full.lean").read_text()
required = set(re.findall(r"^#print axioms (\S+)$", source, re.M))
assert required, "No declarations listed for audit"
allowed = {"propext", "Classical.choice", "Quot.sound"}
reports = Path(sys.argv[1]).read_text()
for name, no_axioms, axioms in re.findall(
    r"'([^']+)' (does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])", reports
):
    extra = {entry.strip() for entry in axioms.split(",") if entry.strip()} - allowed
    if extra:
        raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    required.discard(name)
if required:
    raise SystemExit(f"Missing axiom reports for {sorted(required)}")
print("P6b headline declarations checked using only the standard axioms")
PY
