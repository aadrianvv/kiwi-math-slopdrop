#!/usr/bin/env bash
# Replay strict-order reuse and the three named walk laws under the pinned Lake project.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.P5b.Ranked KiwiLean.P5b.Models
for f in Strict Comparison Examples Prediction Ranked Models; do
    lake env lean -DwarningAsError=true -Dpp.fullNames=true "KiwiLean/P5b/$f.lean" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
required = {
    "KiwiLean.P5b.no_ties", "KiwiLean.P5b.density_comparison",
    "KiwiLean.P5b.Comparison.refutation", "KiwiLean.P5b.Comparison.lower_probability",
    "KiwiLean.P5b.ranked_gaussian", "KiwiLean.P5b.ranked_uniform", "KiwiLean.P5b.ranked_laplace",
    "KiwiLean.P5b.three_predictions",
}
missing = required.difference(name for name, _ in reports)
if missing:
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in reports:
    bad = {a.strip() for a in raw.split(",") if a.strip()} - allowed
    if bad:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
print("Checked P5b strict comparison, refutation, and all three named walks.")
PY
