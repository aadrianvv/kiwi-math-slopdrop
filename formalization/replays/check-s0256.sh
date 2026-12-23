set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake build Mathlib.Analysis.InnerProductSpace.Orientation Mathlib.Analysis.CStarAlgebra.Matrix \
  Mathlib.Analysis.SpecificLimits.Basic Mathlib.Analysis.Polynomial.Order \
  Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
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
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0256/MatrixNorm.olean" KiwiLean/S0256/MatrixNorm.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0256/SignAverage.olean" KiwiLean/S0256/SignAverage.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0256/Eigenvalue.olean" KiwiLean/S0256/Eigenvalue.lean
lean -j1 -DwarningAsError=true --error=hasSorry checks/S0256Audit.lean
