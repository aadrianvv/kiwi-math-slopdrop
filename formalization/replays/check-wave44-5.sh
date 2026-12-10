#!/usr/bin/env bash
# Run from any directory after Lake's pinned mathlib cache is installed.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KiwiLean.Wave44_5
modules=(
  Borders Counting Density Functional AnalyticBase Continuation
  PoleGerms ExactPoleSet NoAlgebraicRelation NaturalBoundary Nishioka NonDfinite
  OrbitArithmetic AuxEvaluation AffineSpecialization DirectTranscendence
)
for mod in "${modules[@]}"; do
  lake env lean -j1 -DwarningAsError=true "KiwiLean/Wave44_5Support/Wave44_5$mod.lean"
done
lake env lean -j1 -DwarningAsError=true KiwiLean/Wave44_5.lean
