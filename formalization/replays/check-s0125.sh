set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake build Mathlib.Data.ZMod.Basic Mathlib.Data.Finset.Lattice.Basic \
  Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.Module Mathlib.Tactic.NormNum \
  Mathlib.Basic.Real.Basic Mathlib.Tactic.Ring Mathlib.Tactic.Linarith \
  Mathlib.Tactic.LinearCombination Mathlib.Algebra.Module.Submodule.Union \
  Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.FieldSimp \
  Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset \
  Mathlib.Algebra.BigOperators.Field
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
old=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$cold"
IFS=: read -ra paths <<< "$old"
for path in "${paths[@]}"; do
  [[ "$path" == "$PWD/.lake/build/lib/lean" || "$path" == ".lake/build/lib/lean" ]] && continue
  export LEAN_PATH="$LEAN_PATH:$path"
done
sha256sum -c replays/s0125-source.sha256
mkdir -p "$cold/KiwiLean/S0125"
for module in Flow Balancing PositiveRelation Design Coordinate; do
  lean -j1 -DwarningAsError=true --error=hasSorry \
    -o "$cold/KiwiLean/S0125/$module.olean" "KiwiLean/S0125/$module.lean"
done
lean -j1 -DwarningAsError=true --error=hasSorry checks/S0125Audit.lean
