#!/usr/bin/env bash
# Check the n−4 stack-sortable descent diagonal.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
logs="$(mktemp -d)"
trap 'rm -rf "$logs"' EXIT
checkdir=../results/enumerative-combinatorics/wave-56-7-real-rooted-n-minus-4-stack-sortable/checks
python3 "$checkdir/replay-lean-finite.py" KiwiLean/Wave56_7FiniteHybrid.lean "$checkdir/west-n-minus-4-sign-certificate.txt"
lake build KiwiLean.Wave56_7
files=(KiwiLean/Wave56_7*.lean)
for file in "${files[@]}"; do
    # The certificate enables warningAsError in its source. The Lake build
    # has already checked all 124 rows. Import its result to audit the axioms.
    if [[ "$file" == KiwiLean/Wave56_7FiniteCertificate.lean ]]; then
        lake env lean -j1 -DwarningAsError=true --stdin <<'LEAN' | tee -a "$logs/axioms"
import KiwiLean.Wave56_7FiniteCertificate
#print axioms KiwiLean.Wave56_7.westFiniteCheck_verified
#print axioms KiwiLean.Wave56_7.west6_finite_distinct_negative_roots
LEAN
        continue
    fi
    printf '\nChecking %s\n' "$file"
    lake env lean -j1 -DwarningAsError=true "$file" | tee -a "$logs/axioms"
done
python3 - "$logs/axioms" <<'PY'
import re, sys
from pathlib import Path
out = Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
reports = re.findall(r"depends on axioms:\s*\[([^]]*)\]", out)
for name in ["westFiniteCheck_verified", "west6_formula_diagonal", "west_diagonal"]:
    if f"'KiwiLean.Wave56_7.{name}' depends on axioms:" not in out:
        raise SystemExit(f"Missing axiom report for {name}")
for report in reports:
    deps = {x.strip() for x in report.split(",") if x.strip()}
    if not deps <= allowed:
        raise SystemExit(f"Unexpected dependencies: {sorted(deps - allowed)}")
print(f"{len(reports)} printed axiom reports use only the standard axioms")
PY
