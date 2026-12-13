#!/usr/bin/env bash
# Replay the checked P5d endpoints, not the general exponential-moment extension.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.P5d.HighDimension KiwiLean.P5d.GaussianLogLog
for f in CanonicalExponent AttainedExponent HighDimension CanonicalApproximation GaussianLogLog; do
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
    "KiwiLean.P5d.WalkIID.gaussian_loglog",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in reports.items():
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
print("Checked P5d fixed-covariance, attainment, high-dimensional and finite Gaussian endpoints.")
PY
