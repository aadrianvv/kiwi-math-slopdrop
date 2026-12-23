#!/usr/bin/env bash
# Replay the full S0141 simplex-cycle inequality, including the ambient-space version.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.S0141.Ambient
for f in Basic Volume Main Ambient; do
    lake env lean -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true "KiwiLean/S0141/$f.lean" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text()))
required = {
    "KiwiLean.S0141.lassak_simplex_cycle_ambient",
    "KiwiLean.S0141.lassak_simplex_cycle_rpow",
    "KiwiLean.S0141.triangle_perimeter_ge_three_sqrt_three",
    "KiwiLean.S0141.edgeOf_ne_zero_of_linearIndependent",
    "KiwiLean.S0141.volumeE_comp_isometry",
    "KiwiLean.S0141.simplexVolume_normalized",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in reports.items():
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
print("Checked S0141 simplex-cycle inequality in ambient dimension and both scalar forms.")
PY
