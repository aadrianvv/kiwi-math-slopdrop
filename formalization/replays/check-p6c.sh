#!/usr/bin/env bash
# Build the proof and replay its P6c modules with warnings as errors.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
targets=(KiwiLean.P6c)
for file in KiwiLean/P6c/*.lean; do
    targets+=("${file%.lean}")
done
lake build "${targets[@]//\//.}"
for file in KiwiLean/P6c/*.lean KiwiLean/P6c.lean; do
    lake env lean -DwarningAsError=true "$file" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
required = {
    "KiwiLean.P6c.linear_fishburn_trotter",
    "KiwiLean.P6c.eventual_affine_classification",
    "KiwiLean.P6c.Structure.attained_growth",
    "KiwiLean.P6c.Structure.eventual_sparse_affine",
    "KiwiLean.P6c.Structure.eventual_sparse_shortfall",
    "KiwiLean.P6c.Join.complete_join",
    "KiwiLean.P6c.rational_endpoint_no_tie",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, report in reports:
    extra = {x.strip() for x in report.split(",") if x.strip()} - allowed
    if extra:
        raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    required.discard(name)
if required:
    raise SystemExit(f"Missing axiom reports for {sorted(required)}")
print("P6c checked using only the standard axioms")
PY
