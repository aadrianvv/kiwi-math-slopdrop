#!/usr/bin/env bash
# Run from any directory after installing the pinned Lean and mathlib cache.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KiwiLean.Wave5_7
for f in KiwiLean/Wave5_7/*.lean KiwiLean/Wave5_7.lean; do
  lake env lean -j1 -DwarningAsError=true "$f"
done
