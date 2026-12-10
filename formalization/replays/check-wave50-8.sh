#!/usr/bin/env bash
# Replay the sharp maximum theorem, the original limit, and the singleton witness.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT

lake build KiwiLean.Wave50_8Sharp KiwiLean.Wave50_8Lower
for source in KiwiLean/Wave50_8*.lean; do
    lake env lean -j1 -DwarningAsError=true "$source" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
allowed = {"propext", "Classical.choice", "Quot.sound"}
required = {
    "KiwiLean.Wave50_8.sharp_uniform_cycle_error",
    "KiwiLean.Wave50_8.sampled_sharp_bounds_of_dvd",
    "KiwiLean.Wave50_8.uniform_cycle_fraction",
    "KiwiLean.Wave50_8.sampled_descent_comparison",
    "KiwiLean.Wave50_8ExactReindex.signedDivisorIdentity",
    "KiwiLean.Wave50_8Necklace.primitiveWords_count_cuts",
    "KiwiLean.Wave50_8Lower.sharp_lower_family",
}
for name, report in reports:
    axioms = {x.strip() for x in report.split(",") if x.strip()}
    if not axioms <= allowed:
        raise SystemExit(f"{name}: unexpected axioms {sorted(axioms - allowed)}")
    required.discard(name)
if required:
    raise SystemExit(f"Missing axiom reports: {sorted(required)}")
print(f"{len(reports)} Wave 50.8 axiom reports passed")
PY
