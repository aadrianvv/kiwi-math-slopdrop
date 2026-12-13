#!/usr/bin/env bash
# Replay the full P5d coordinate-order theorem, including exponential moments.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.P5d.FullFixedCovariance KiwiLean.P5d.GaussianLogLog
for f in CanonicalExponent AttainedExponent HighDimension CanonicalApproximation GaussianLogLog DimensionMaxima ExponentialRate SimpleLogLog FullFixedCovariance; do
    lake env lean -DwarningAsError=true -Dpp.fullNames=true "KiwiLean/P5d/$f.lean" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text()))
required = {
    "KiwiLean.P5d.WalkIID.common_exponent", "KiwiLean.P5d.WalkIID.attained_exponent",
    "KiwiLean.P5d.High.signed_axis_dimension", "KiwiLean.P5d.finite_gaussian_approximation",
    "KiwiLean.P5d.WalkIID.gaussian_loglog", "KiwiLean.P5d.dimension_maxima",
    "KiwiLean.P5d.WalkIID.exponential_loglog", "KiwiLean.P5d.WalkIID.exponential_loglog_of_norm",
    "KiwiLean.P5d.Simple.simple_loglog", "KiwiLean.P5d.full_fixed_covariance_theorem",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in reports.items():
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
print("Checked P5d fixed-covariance, attainment, Gaussian accuracy, exponential-moment and high-dimensional endpoints.")
PY
