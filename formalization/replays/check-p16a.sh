#!/usr/bin/env bash
# Build the proof and replay each P16a module with warnings as errors.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.P16a
for file in KiwiLean/P16a/*.lean KiwiLean/P16a.lean; do
    lake env lean -j1 -DwarningAsError=true "$file" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
required = {
    "KiwiLean.P16a.prime_support_exponent",
    "KiwiLean.P16a.exponent",
    "KiwiLean.P16a.B_piecewise",
    "KiwiLean.P16a.D_eq_term_iff",
    "KiwiLean.P16a.B_eq_chain",
    "KiwiLean.P16a.B_eq_three",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, report in reports:
    extra = {x.strip() for x in report.split(",") if x.strip()} - allowed
    if extra:
        raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    required.discard(name)
if required:
    raise SystemExit(f"Missing axiom reports for {sorted(required)}")
print("P16a checked using only the standard axioms")
PY
