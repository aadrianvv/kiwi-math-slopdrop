set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake build Mathlib.Basic.Real.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring \
  Mathlib.Data.Fintype.Basic Mathlib.Algebra.BigOperators.Group.Finset.Basic \
  Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Tactic.NormNum Mathlib.Tactic.Linarith Mathlib.Tactic.FinCases \
  Mathlib.Analysis.Real.Sqrt Mathlib.Data.Fintype.BigOperators \
  Mathlib.Tactic.LinearCombination Mathlib.Tactic.FunProp \
  Mathlib.MeasureTheory.Integral.DominatedConvergence \
  Mathlib.MeasureTheory.Integral.Lebesgue.Add \
  Mathlib.Probability.ProbabilityMassFunction.Integrals \
  Mathlib.Basic.ENNReal.BigOperators
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
old=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$cold"
IFS=: read -ra paths <<< "$old"
for path in "${paths[@]}"; do
  [[ "$path" == "$PWD/.lake/build/lib/lean" || "$path" == ".lake/build/lib/lean" ]] && continue
  export LEAN_PATH="$LEAN_PATH:$path"
done
sha256sum -c replays/s0512-source.sha256
mkdir -p "$cold/KiwiLean/S0512"
for module in Dual FiniteLaw General DualPointwise DualExpectation Regimes Mixing Law Reflect Construction Threshold Endpoints Unconstrained Supremum Measure GeneralDual GeneralRegimes GeneralSupremum; do
  lean -j1 -DwarningAsError=true --error=hasSorry \
    -o "$cold/KiwiLean/S0512/$module.olean" "KiwiLean/S0512/$module.lean"
done
lean -j1 -DwarningAsError=true --error=hasSorry checks/S0512Audit.lean
