#!/usr/bin/env bash
# Build the modular core, then check every proof module (legacy modules included).
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
logs="$(mktemp -d)"
trap 'rm -rf "$logs"' EXIT
lake build
lake build KiwiLean.Wave19_1Denominator
lake build KiwiLean.Wave33_1 KiwiLean.Wave2_5Local KiwiLean.Wave36_5Sharp KiwiLean.Wave5_6FullFamily
lake build KiwiLean.Wave20_8 KiwiLean.Wave20_8Cube KiwiLean.Wave10_3Finish
lake build KiwiLean.Wave59_7TreeMetric KiwiLean.Wave59_7Sweep
lake build KiwiLean.Wave3_7CapPair KiwiLean.Wave3_7Packages
lake build KiwiLean.Wave3_7
lake build KiwiLean.Wave32_3
# The certificate enables warningAsError internally. Its full resolution replay
# runs once while building the dependencies of the public theorem.
lake build KiwiLean.Wave51_7Full | tee -a "$logs/axioms"
files=(KiwiLean/*.lean)
for file in "${files[@]}"; do
    [[ "$file" == KiwiLean/Wave51_7Certificate.lean ]] && continue
    printf '\nChecking %s\n' "$file"
    lake env lean -j1 -DwarningAsError=true "$file" | tee -a "$logs/axioms"
done
python3 - "$logs/axioms" <<'PY'
import re, sys
from pathlib import Path
out = Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
reports = re.findall(r"depends on axioms:\s*\[([^]]*)\]", out)
assert reports, "No axiom reports found"
for report in reports:
    deps = {x.strip() for x in report.split(",") if x.strip()}
    if not deps <= allowed:
        raise SystemExit(f"Unexpected dependencies: {sorted(deps - allowed)}")
print(f"{len(reports)} printed axiom reports use only the standard axioms")
PY
