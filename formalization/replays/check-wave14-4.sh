#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
python3 -E replays/generate-wave14-4-certificates.py --check
lake build KiwiLean.Wave14_4Full
audit="$(mktemp)"
trap 'rm -f "$audit"' EXIT
for file in KiwiLean/Wave14_4*.lean; do
    lake env lean -j1 -DwarningAsError=true "$file" | tee -a "$audit"
done
python3 - "$audit" <<'PYCODE'
import re
import sys
from pathlib import Path

output = Path(sys.argv[1]).read_text()
reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output))
required = {"retained3_checked", "retained4_checked", "lambda_polytopal_classification"}
missing = required - {name.rsplit(".", 1)[-1] for name in reports}
if missing:
    raise SystemExit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, report in reports.items():
    unexpected = {axiom.strip() for axiom in report.split(",")} - allowed
    if unexpected:
        raise SystemExit(f"{name} uses unexpected axioms: {sorted(unexpected)}")
print(f"{len(reports)} Wave 14.4 axiom reports passed")
PYCODE
lake env lean -j1 -DwarningAsError=true --run replays/Wave14_4Retention.lean
cd ../results/posets-and-topology/wave-14-4-lambda-sphere-nonpolytopality/checks
python3 -E replay_lambda_certificates.py
python3 -E independent_certificate_check.py
