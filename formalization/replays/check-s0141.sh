#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake build Mathlib.LinearAlgebra.Matrix.Determinant.Basic Mathlib.Logic.Equiv.Fin.Rotate \
  Mathlib.Analysis.MeanInequalities Mathlib.Analysis.SpecialFunctions.Pow.Real \
  Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.Tactic
log="$(mktemp)"
cold="$(mktemp -d)"
trap 'rm -f "$log"; rm -rf "$cold"' EXIT
old=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$cold"
IFS=: read -ra paths <<< "$old"
for path in "${paths[@]}"; do
  [[ "$path" == "$PWD/.lake/build/lib/lean" || "$path" == ".lake/build/lib/lean" ]] && continue
  export LEAN_PATH="$LEAN_PATH:$path"
done
sha256sum -c replays/s0141-source.sha256
mkdir -p "$cold/KiwiLean/S0141"
for f in Basic Volume Main Ambient; do
  lean -j1 -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true \
    -o "$cold/KiwiLean/S0141/$f.olean" "KiwiLean/S0141/$f.lean" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path
pairs = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
reports = dict(pairs)
required = {
    "KiwiLean.S0141.lassak_simplex_cycle_ambient",
    "KiwiLean.S0141.lassak_simplex_cycle_ambient_rpow",
    "KiwiLean.S0141.lassak_simplex_cycle_rpow",
    "KiwiLean.S0141.triangle_perimeter_ge_three_sqrt_three",
    "KiwiLean.S0141.edgeOf_ne_zero_of_linearIndependent",
    "KiwiLean.S0141.volumeE_comp_isometry",
    "KiwiLean.S0141.simplexVolume_normalized",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in pairs:
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
print(f"Checked S0141 ambient powered/root forms and planar corollary ({len(pairs)} axiom reports).")
PY
