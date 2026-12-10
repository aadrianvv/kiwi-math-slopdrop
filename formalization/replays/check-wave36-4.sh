#!/usr/bin/env bash
# Run from any directory after Lake's pinned mathlib cache is installed.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KiwiLean.Wave36_4
for f in KiwiLean/Wave36_4Support/*.lean; do
  lake env lean -j1 -DwarningAsError=true "$f"
done
lake env lean -j1 -DwarningAsError=true KiwiLean/Wave36_4.lean
