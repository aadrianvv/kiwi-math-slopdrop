#!/usr/bin/env bash
# Check the quantitative Helly theorem for every retained dimension.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
logs="$(mktemp -d)"
trap 'rm -rf "$logs"' EXIT
lake build KiwiLean.Wave2_6AllDimensions
files=(KiwiLean/Wave2_6*.lean)
for file in "${files[@]}"; do
    printf '\nChecking %s\n' "$file"
    lake env lean -j1 -DwarningAsError=true "$file" | tee -a "$logs/axioms"
done
python3 - "$logs/axioms" <<'PY'
import re, sys
from pathlib import Path
out = Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
reports = re.findall(r"depends on axioms:\s*\[([^]]*)\]", out)
if "'KiwiLean.Wave2_6.five_point_lattice_helly_all_positive' depends on axioms:" not in out:
    raise SystemExit("Missing axiom report for the complete Helly theorem")
for report in reports:
    deps = {x.strip() for x in report.split(",") if x.strip()}
    if not deps <= allowed:
        raise SystemExit(f"Unexpected dependencies: {sorted(deps - allowed)}")
print(f"{len(reports)} printed axiom reports use only the standard axioms")
PY
