#!/usr/bin/env bash
# Replay the affirmative answer to Averkov et al., Open Question 2.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.P9a.UniformHelly KiwiLean.P9a.QuasiTotal
for f in PolynomialWidth UniformReduction UniformHelly QuasiTotal; do
    lake env lean -DwarningAsError=true -Dpp.fullNames=true "KiwiLean/P9a/$f.lean" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text()))
required = {
    "KiwiLean.P9a.uniform_helly",
    "KiwiLean.P9a.total_envelope",
    "KiwiLean.P9a.uniform_of_total",
    "KiwiLean.P9a.quasipolynomial_total",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in reports.items():
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
print("Checked the uniform quantitative lattice Helly theorem in all positive dimensions and point counts and the quasipolynomial vertex bound.")
PY
