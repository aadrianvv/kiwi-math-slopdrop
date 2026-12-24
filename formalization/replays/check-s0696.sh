set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake build Mathlib.Data.Fintype.BigOperators \
  Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Ring \
  Mathlib.Data.ZMod.Basic Mathlib.Combinatorics.SimpleGraph.Basic \
  Mathlib.Data.List.Permutation Mathlib.Data.List.Induction \
  Mathlib.Data.Nat.Factorial.Basic Mathlib.Data.List.NodupEquivFin \
  Mathlib.Data.List.FinRange Mathlib.Data.Finset.Card \
  Mathlib.Combinatorics.SimpleGraph.Hamiltonian Mathlib.Combinatorics.SimpleGraph.Matching \
  Mathlib.Logic.Equiv.Option \
  Mathlib.Data.List.Interleave \
  Mathlib.Tactic.Abel Mathlib.Data.List.ChainOfFn \
  Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.BigOperators.Pi \
  Mathlib.Combinatorics.SimpleGraph.DegreeSum \
  Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected \
  Mathlib.Combinatorics.SimpleGraph.Clique Mathlib.Basic.Real.Basic \
  Mathlib.Analysis.SpecialFunctions.Stirling \
  Mathlib.Analysis.Complex.ExponentialBounds
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
old=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$cold"
IFS=: read -ra paths <<< "$old"
for path in "${paths[@]}"; do
  [[ "$path" == "$PWD/.lake/build/lib/lean" || "$path" == ".lake/build/lib/lean" ]] && continue
  export LEAN_PATH="$LEAN_PATH:$path"
done
sha256sum -c replays/s0696-source.sha256
mkdir -p "$cold/KiwiLean/S0696"
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/UniqueSums.olean" KiwiLean/S0696/UniqueSums.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/Modular.olean" KiwiLean/S0696/Modular.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/Cycle.olean" KiwiLean/S0696/Cycle.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/Gray.olean" KiwiLean/S0696/Gray.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/Inverse.olean" KiwiLean/S0696/Inverse.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/Delete.olean" KiwiLean/S0696/Delete.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/Surface.olean" KiwiLean/S0696/Surface.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/Links.olean" KiwiLean/S0696/Links.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/DLinks.olean" KiwiLean/S0696/DLinks.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/BLinks.olean" KiwiLean/S0696/BLinks.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/Counts.olean" KiwiLean/S0696/Counts.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/Connected.olean" KiwiLean/S0696/Connected.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/EdgeCounts.olean" KiwiLean/S0696/EdgeCounts.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/TriangleCounts.olean" KiwiLean/S0696/TriangleCounts.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/Orientability.olean" KiwiLean/S0696/Orientability.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/Genus.olean" KiwiLean/S0696/Genus.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/Flag.olean" KiwiLean/S0696/Flag.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/Density.olean" KiwiLean/S0696/Density.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/Order.olean" KiwiLean/S0696/Order.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/PaddingDensity.olean" KiwiLean/S0696/PaddingDensity.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/Stellar.olean" KiwiLean/S0696/Stellar.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/StellarLinks.olean" KiwiLean/S0696/StellarLinks.lean
lean -j1 -DwarningAsError=true --error=hasSorry \
  -o "$cold/KiwiLean/S0696/StellarS0696.olean" KiwiLean/S0696/StellarS0696.lean
lean -j1 -DwarningAsError=true --error=hasSorry checks/S0696Audit.lean
