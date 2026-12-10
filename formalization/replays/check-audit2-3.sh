#!/usr/bin/env bash
# Build the all-order sextic cover theorem and check its proof modules.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
logs="$(mktemp -d)"
trap 'rm -rf "$logs"' EXIT
lake build KiwiLean.Audit2_3
files=(KiwiLean/Audit2_3*.lean)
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
for theorem in ("sextic_minimum_cover", "sextic_minimum_cover_rational"):
    if f"'KiwiLean.Audit2_3.{theorem}' depends on axioms:" not in out:
        raise SystemExit(f"Missing axiom report for {theorem}")
for report in reports:
    deps = {x.strip() for x in report.split(",") if x.strip()}
    if not deps <= allowed:
        raise SystemExit(f"Unexpected dependencies: {sorted(deps - allowed)}")
print(f"{len(reports)} printed axiom reports use only the standard axioms")
PY
