#!/usr/bin/env bash
# Run from any directory after Lake's pinned mathlib cache is installed.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KiwiLean.Wave51_2ForestSingletonLaw
for f in KiwiLean/Wave51_2ForestSupport/*.lean; do
  lake env lean -j1 -DwarningAsError=true "$f"
done
lake env lean -j1 -DwarningAsError=true KiwiLean/Wave51_2ForestSingletonLaw.lean
