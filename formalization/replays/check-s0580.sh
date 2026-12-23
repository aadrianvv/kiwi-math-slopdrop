set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake build Mathlib.Analysis.Matrix.Normed \
  Mathlib.Analysis.Normed.Algebra.MatrixExponential \
  Mathlib.Analysis.Normed.Module.FiniteDimension \
  Mathlib.Analysis.SpecialFunctions.ImproperIntegrals \
  Mathlib.Analysis.SpecialFunctions.Log.Basic \
  Mathlib.Analysis.Complex.Exponential \
  Mathlib.Basic.NNReal.Defs
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
old=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$cold"
IFS=: read -ra paths <<< "$old"
for path in "${paths[@]}"; do
  [[ "$path" == "$PWD/.lake/build/lib/lean" || "$path" == ".lake/build/lib/lean" ]] && continue
  export LEAN_PATH="$LEAN_PATH:$path"
done
sha256sum -c replays/s0580-source.sha256
mkdir -p "$cold/KiwiLean/S0001" "$cold/KiwiLean/S0580"
for module in MeetingFinite Poisson HittingSeries SetSeries Uniformization SetUniformization UniformizedSemigroup PoissonBlock; do
  lean -j1 -DwarningAsError=true --error=hasSorry \
    -o "$cold/KiwiLean/S0001/$module.olean" "KiwiLean/S0001/$module.lean"
done
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0580/TwoState.olean" KiwiLean/S0580/TwoState.lean
lean -j1 -DwarningAsError=true --error=hasSorry checks/S0580Audit.lean
