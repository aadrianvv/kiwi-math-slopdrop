set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake build Mathlib.Basic.Real.Basic Mathlib.Analysis.InnerProductSpace.Basic \
  Mathlib.Tactic.Linarith Mathlib.Data.Nat.Digits.Lemmas Mathlib.Data.List.Indexes \
  Mathlib.Data.List.OfFn Mathlib.Data.Fintype.BigOperators Mathlib.Algebra.BigOperators.Fin \
  Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Data.ZMod.Basic \
  Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.Basic.Real.Basic \
  Mathlib.Algebra.Order.Chebyshev Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity \
  Mathlib.Algebra.Field.ZMod Mathlib.GroupTheory.Index \
  Mathlib.Data.Finset.Sort Mathlib.Algebra.Order.Archimedean.Basic \
  Mathlib.Algebra.Group.Pointwise.Finset.Basic Mathlib.Tactic.FieldSimp \
  Mathlib.NumberTheory.Bertrand Mathlib.Order.Filter.AtTopBot.Tendsto \
  Mathlib.Analysis.SpecificLimits.Basic Mathlib.Topology.Algebra.Order.Field \
  Mathlib.Analysis.Complex.ExponentialBounds Mathlib.Analysis.SpecialFunctions.Log.Basic
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
old=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$cold"
IFS=: read -ra paths <<< "$old"
for path in "${paths[@]}"; do
  [[ "$path" == "$PWD/.lake/build/lib/lean" || "$path" == ".lake/build/lib/lean" ]] && continue
  export LEAN_PATH="$LEAN_PATH:$path"
done
sha256sum -c replays/s0282-source.sha256
mkdir -p "$cold/KiwiLean/S0282"
for module in Geometry Embedding Syndrome Progressions Selection Random ShortVectors Pairs Sphere Sign SignTransfer Shell Sums Mass Construction Cardinality IntegerMass Parameters Explicit Sequence Growth Closure; do
  lean -j1 -DwarningAsError=true --error=hasSorry \
    -o "$cold/KiwiLean/S0282/$module.olean" "KiwiLean/S0282/$module.lean"
done
lean -j1 -DwarningAsError=true --error=hasSorry checks/S0282Audit.lean
