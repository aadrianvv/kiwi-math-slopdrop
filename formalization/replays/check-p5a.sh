#!/usr/bin/env bash
# Build the proof and replay each P5a module with warnings as errors.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.P5a
printf '%s\0' KiwiLean/P5a/*.lean KiwiLean/P5a.lean |
    lake env xargs -0 -P "${REPLAY_JOBS:-1}" -n 1 lean -j1 -DwarningAsError=true | tee -a "$log"
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
required = {
    "KiwiLean.P5a.IID.reach_add",
    "KiwiLean.P5a.IID.lower_tail",
    "KiwiLean.P5a.IID.upper_tail",
    "KiwiLean.P5a.IID.reverse_markov",
    "KiwiLean.P5a.IID.tight",
    "KiwiLean.P5a.IID.sqrt_le_mean",
    "KiwiLean.P5a.IID.mean_upper_tail",
    "KiwiLean.P5a.IID.mean_lower_tail",
    "KiwiLean.P5a.IID.ae_mean_comparison",
    "KiwiLean.P5a.IID.ae_log_power",
    "KiwiLean.P5a.IID.ae_of_sharp_mean",
    "KiwiLean.P5a.sum_clock_le",
    "KiwiLean.P5a.exists_clock_scale",
    "KiwiLean.P5a.integral_weighted_clockNoise_sub_sq_le",
    "KiwiLean.P5a.simultaneous_bernstein_polynomial",
    "KiwiLean.P5a.clockComparison_tail",
    "KiwiLean.P5a.mean_clock_imbalance",
    "KiwiLean.P5a.upper_of_tree",
    "KiwiLean.P5a.tree_comparison_sum",
    "KiwiLean.P5a.refinement_sum",
    "KiwiLean.P5a.generation_log_mgf_le",
    "KiwiLean.P5a.offspring_band_gain",
    "KiwiLean.P5a.offspring_weighted_mgf",
    "KiwiLean.P5a.forest_split_drift",
    "KiwiLean.P5a.query_split_drift",
    "KiwiLean.P5a.Iteration.LocalBounds.lower",
    "KiwiLean.P5a.Iteration.LocalBounds.tail",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, report in reports:
    extra = {x.strip() for x in report.split(",") if x.strip()} - allowed
    if extra:
        raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    required.discard(name)
if required:
    raise SystemExit(f"Missing axiom reports for {sorted(required)}")
print("P5a checked using only the standard axioms")
PY
