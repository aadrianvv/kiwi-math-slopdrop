set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake build Mathlib.Data.Int.GCD Mathlib.Basic.Real.Basic \
  Mathlib.Analysis.Convex.Segment Mathlib.Tactic.Linarith \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.Module Mathlib.Data.Finset.Card \
  Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic \
  Mathlib.MeasureTheory.Group.Measure Mathlib.MeasureTheory.Measure.Prod \
  Mathlib.Dynamics.Ergodic.Action.Regular Mathlib.Algebra.Order.Floor.Ring \
  Mathlib.Data.Set.Card.Arithmetic
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
old=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$cold"
IFS=: read -ra paths <<< "$old"
for path in "${paths[@]}"; do
  [[ "$path" == "$PWD/.lake/build/lib/lean" || "$path" == ".lake/build/lib/lean" ]] && continue
  export LEAN_PATH="$LEAN_PATH:$path"
done
sha256sum -c replays/s0605-source.sha256
mkdir -p "$cold/KiwiLean/S0605"
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0605/Lattice.olean" KiwiLean/S0605/Lattice.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0605/Periodic.olean" KiwiLean/S0605/Periodic.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0605/Compact.olean" KiwiLean/S0605/Compact.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0605/Normalized.olean" KiwiLean/S0605/Normalized.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0605/Phase.olean" KiwiLean/S0605/Phase.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0605/Intensity.olean" KiwiLean/S0605/Intensity.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0605/Large.olean" KiwiLean/S0605/Large.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0605/Closure.olean" KiwiLean/S0605/Closure.lean
lean -j1 -DwarningAsError=true --error=hasSorry checks/S0605Audit.lean
