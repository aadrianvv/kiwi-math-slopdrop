set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake build Mathlib.Analysis.InnerProductSpace.Orientation Mathlib.Analysis.CStarAlgebra.Matrix \
  Mathlib.Analysis.SpecificLimits.Basic Mathlib.Analysis.Polynomial.Order \
  Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff Mathlib.LinearAlgebra.Matrix.ToLinearEquiv \
  Mathlib.Order.ConditionallyCompleteLattice.Finset Mathlib.Analysis.InnerProductSpace.PiL2 \
  Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.LinearAlgebra.Matrix.Charpoly.Basic \
  Mathlib.Tactic.FinCases Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
old=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$cold"
IFS=: read -ra paths <<< "$old"
for path in "${paths[@]}"; do
  [[ "$path" == "$PWD/.lake/build/lib/lean" || "$path" == ".lake/build/lib/lean" ]] && continue
  export LEAN_PATH="$LEAN_PATH:$path"
done
sha256sum -c replays/s0256-source.sha256
mkdir -p "$cold/KiwiLean/S0256"
for module in MatrixNorm SignAverage Eigenvalue Radius Orthonormal Elsner Perron Sharpness; do
  lean -j1 -DwarningAsError=true --error=hasSorry \
    -o "$cold/KiwiLean/S0256/$module.olean" "KiwiLean/S0256/$module.lean"
done
lean -j1 -DwarningAsError=true --error=hasSorry checks/S0256Audit.lean
