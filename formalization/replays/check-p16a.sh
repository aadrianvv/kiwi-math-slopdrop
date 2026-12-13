#!/usr/bin/env bash
# Build the proof and replay each P16a module with warnings as errors.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.P16a
printf '%s\0' KiwiLean/P16a/*.lean KiwiLean/P16a.lean |
    lake env xargs -0 -P "${REPLAY_JOBS:-1}" -n 1 lean -j1 -DwarningAsError=true | tee -a "$log"
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
required = {
    "KiwiLean.P16a.crossover_upper",
    "KiwiLean.P16a.forest_excess",
    "KiwiLean.P16a.global_upper_uniform",
    "KiwiLean.P16a.global_approximation",
    "KiwiLean.P16a.within_log_f",
    "KiwiLean.P16a.tilted_upper",
    "KiwiLean.P16a.tilted_compare",
    "KiwiLean.P16a.global_subcritical",
    "KiwiLean.P16a.global_lower",
    "KiwiLean.P16a.global_lower_uniform",
    "KiwiLean.P16a.transition_equivalent",
    "KiwiLean.P16a.transition_upper",
    "KiwiLean.P16a.alteration_branch",
    "KiwiLean.P16a.dense_equivalent",
    "KiwiLean.P16a.sharp_equivalent",
    "KiwiLean.P16a.sharp_error",
    "KiwiLean.P16a.quantile",
    "KiwiLean.P16a.quantile_equivalent",
    "KiwiLean.P16a.le_omegaQuantile",
    "KiwiLean.P16a.prime_support_log",
    "KiwiLean.P16a.log_equivalent",
    "KiwiLean.P16a.uniform_log",
    "KiwiLean.P16a.moderate_equivalent",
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
