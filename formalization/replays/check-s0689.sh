set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$(git rev-parse --show-toplevel)"
export PATH="$root/.toolchain/lean-4.35.0-linux/bin:$HOME/.elan/bin:$PATH"
lake build Mathlib.Data.Finsupp.Order Mathlib.Data.Nat.Factorial.Basic \
  Mathlib.Basic.Real.Basic Mathlib.Analysis.SpecificLimits.Basic \
  Mathlib.Topology.Algebra.InfiniteSum.Real Mathlib.Topology.MetricSpace.Defs \
  Mathlib.Analysis.Normed.Lp.lpSpace Mathlib.Analysis.Normed.Group.Quotient \
  Mathlib.Data.ZMod.Basic Mathlib.GroupTheory.Index \
  Mathlib.Topology.Algebra.Group.ClosedSubgroup Mathlib.Topology.Algebra.Group.Subgroup \
  Mathlib.Topology.Algebra.OpenSubgroup Mathlib.Topology.Connected.TotallyDisconnected \
  Mathlib.Topology.InductiveDimension.Functions Mathlib.Topology.Instances.Real.Lemmas \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
old=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$cold"
IFS=: read -ra paths <<< "$old"
for path in "${paths[@]}"; do
  [[ "$path" == "$PWD/.lake/build/lib/lean" || "$path" == ".lake/build/lib/lean" ]] && continue
  export LEAN_PATH="$LEAN_PATH:$path"
done
sha256sum -c replays/s0689-source.sha256
mkdir -p "$cold/KiwiLean/S0689"
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0689/Factorial.olean" KiwiLean/S0689/Factorial.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0689/Lower.olean" KiwiLean/S0689/Lower.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0689/General.olean" KiwiLean/S0689/General.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0689/Weighted.olean" KiwiLean/S0689/Weighted.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0689/Lp.olean" KiwiLean/S0689/Lp.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0689/Quotient.olean" KiwiLean/S0689/Quotient.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0689/PartialSums.olean" KiwiLean/S0689/PartialSums.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0689/Greedy.olean" KiwiLean/S0689/Greedy.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0689/Recovery.olean" KiwiLean/S0689/Recovery.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0689/Section.olean" KiwiLean/S0689/Section.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0689/FixedPoint.olean" KiwiLean/S0689/FixedPoint.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0689/Dimension.olean" KiwiLean/S0689/Dimension.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0689/LowerDimension.olean" KiwiLean/S0689/LowerDimension.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0689/Generators.olean" KiwiLean/S0689/Generators.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0689/FactorialCyclic.olean" KiwiLean/S0689/FactorialCyclic.lean
lean -j1 -DwarningAsError=true --error=hasSorry checks/S0689Audit.lean
