#!/usr/bin/env bash
# Build the proof and replay each P11a module with warnings as errors.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.P11a
for file in KiwiLean/P11a/*.lean KiwiLean/P11a.lean; do
    lake env lean -j1 -DwarningAsError=true "$file" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
required = {
    "KiwiLean.P11a.firstEndpoint_lower",
    "KiwiLean.P11a.secondEndpoint_lower",
    "KiwiLean.P11a.firstEndpoint_upper",
    "KiwiLean.P11a.secondEndpoint_upper",
    "KiwiLean.P11a.square_endpoint_log_power",
    "KiwiLean.P11a.fourth_endpoint_log_power",
    "KiwiLean.P11a.no_common_order",
    "KiwiLean.P11a.no_uniform_order_in_ford_range",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, report in reports:
    extra = {x.strip() for x in report.split(",") if x.strip()} - allowed
    if extra:
        raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    required.discard(name)
if required:
    raise SystemExit(f"Missing axiom reports for {sorted(required)}")
print("P11a checked using only the standard axioms")
PY
