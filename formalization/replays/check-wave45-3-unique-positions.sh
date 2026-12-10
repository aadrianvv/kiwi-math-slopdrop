#!/usr/bin/env bash
# Run after Lake's pinned mathlib cache is installed.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KiwiLean.Wave45_3UniquePositions
for f in KiwiLean/Wave45_3Support/*.lean; do
  lake env lean -j1 -DwarningAsError=true "$f"
done
lake env lean -j1 -DwarningAsError=true KiwiLean/Wave45_3UniquePositions.lean
