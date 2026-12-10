#!/usr/bin/env bash
# Run from any directory after Lake's pinned mathlib cache is installed.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KiwiLean.SpeyerP2a
modules=(
  SpeyerMatroidPivot SpeyerGreedyRankInsert SpeyerActualGreedyOrders
  SpeyerMixedQuadratic SpeyerQuadraticRoots SpeyerQuadraticRootCases
  SpeyerActualQuadraticNumerator SpeyerInsertionDenominator SpeyerMarkedCancellation
  SpeyerActualDenominator SpeyerActualQuadraticLocalization SpeyerActualQuadraticDifference
  SpeyerActualOrderGrouping SpeyerActualQuadraticGlobal SpeyerQuadraticInduction
  SpeyerActualMinorData SpeyerP2aRelative SpeyerMixedFanWeight
)
for mod in "${modules[@]}"; do
  lake env lean -j1 -DwarningAsError=true "KiwiLean/SpeyerP2aSupport/$mod.lean"
done
lake env lean -j1 -DwarningAsError=true KiwiLean/SpeyerP2a.lean
