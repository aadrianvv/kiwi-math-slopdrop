#!/usr/bin/env bash
# Build the proof and replay each R011 module with warnings as errors.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.R011
for file in KiwiLean/R011*.lean; do
    lake env lean -j1 -DwarningAsError=true "$file" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
required = {
    "KiwiLean.R011.acz_formula",
    "KiwiLean.R011.acz_intersection_equality",
    "KiwiLean.R011.acz_union_equality",
    "KiwiLean.R011.acz_union",
    "KiwiLean.R011.acz_intersection",
    "KiwiLean.R011.acz_bound",
    "KiwiLean.R011.acz_equality",
    "KiwiLean.R011.acz_small_equality",
    "KiwiLean.R011.zero_equality",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, report in reports:
    extra = {x.strip() for x in report.split(",") if x.strip()} - allowed
    if extra:
        raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    required.discard(name)
if required:
    raise SystemExit(f"Missing axiom reports for {sorted(required)}")
print("R011 checked using only the standard axioms")
PY
