#!/usr/bin/env bash
# Build the proof and replay its R001 modules with warnings as errors.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.R001.PeriodSpectrum
for file in KiwiLean/R001/*.lean; do
    lake env lean -DwarningAsError=true "$file" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
required = {
    "KiwiLean.R001.mcmullen_periods",
    "KiwiLean.R001.exterior_penultimate_formula",
    "KiwiLean.R001.r001_full_characterization",
    "KiwiLean.R001.r001_fixed_index_period_spectrum",
    "KiwiLean.R001.r001_minimal_indices_for_periods",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, report in reports:
    extra = {x.strip() for x in report.split(",") if x.strip()} - allowed
    if extra:
        raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    required.discard(name)
if required:
    raise SystemExit(f"Missing axiom reports for {sorted(required)}")
print("R001 checked using only the standard axioms")
PY
