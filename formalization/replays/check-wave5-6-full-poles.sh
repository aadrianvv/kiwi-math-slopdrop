#!/usr/bin/env bash
# Run from any directory after installing the pinned Lean and mathlib cache.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KiwiLean.Wave5_6Continuation.FullPole
for f in KiwiLean/Wave5_6Continuation/*.lean; do
  lake env lean -j1 -DwarningAsError=true "$f"
done
