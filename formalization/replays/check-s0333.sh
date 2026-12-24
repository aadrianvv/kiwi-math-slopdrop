set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake build Mathlib.Algebra.Field.GeomSum Mathlib.Algebra.Order.GroupWithZero.Basic \
  Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Basic.Real.Basic \
  Mathlib.Tactic.NormNum Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp \
  Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fin.Tuple.Basic \
  Mathlib.Algebra.BigOperators.Group.Finset.Basic \
  Mathlib.Algebra.BigOperators.Group.Finset.Sigma \
  Mathlib.Algebra.BigOperators.Group.Finset.Piecewise \
  Mathlib.Probability.ProbabilityMassFunction.Constructions \
  Mathlib.Basic.ENNReal.BigOperators Mathlib.Tactic.SimpRw \
  Mathlib.Data.Fintype.OfMap Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Logic.Equiv.Basic
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
old=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$cold"
IFS=: read -ra paths <<< "$old"
for path in "${paths[@]}"; do
  [[ "$path" == "$PWD/.lake/build/lib/lean" || "$path" == ".lake/build/lib/lean" ]] && continue
  export LEAN_PATH="$LEAN_PATH:$path"
done
sha256sum -c replays/s0333-source.sha256
mkdir -p "$cold/KiwiLean/S0333"
for module in Rank FinPath Chain Flow Routing RankChain Projection Family General Closure; do
  lean -j1 -DwarningAsError=true --error=hasSorry \
    -o "$cold/KiwiLean/S0333/$module.olean" "KiwiLean/S0333/$module.lean"
done
lean -j1 -DwarningAsError=true --error=hasSorry checks/S0333Audit.lean
