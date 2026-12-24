#!/usr/bin/env bash
# Build the proof and replay each P7a module with warnings as errors.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.P7a
for file in KiwiLean/P7a/*.lean KiwiLean/P7a.lean; do
    lake env lean -j1 -DwarningAsError=true "$file" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
required = {
    "KiwiLean.P7a.exists_optimal",
    "KiwiLean.P7a.fixed_lower",
    "KiwiLean.P7a.fixed_bounds",
    "KiwiLean.P7a.gamma_min",
    "KiwiLean.P7a.fixed_deficit",
    "KiwiLean.P7a.growing_deficit",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, report in reports:
    extra = {x.strip() for x in report.split(",") if x.strip()} - allowed
    if extra:
        raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    required.discard(name)
if required:
    raise SystemExit(f"Missing axiom reports for {sorted(required)}")
print("P7a checked using only the standard axioms")
PY
