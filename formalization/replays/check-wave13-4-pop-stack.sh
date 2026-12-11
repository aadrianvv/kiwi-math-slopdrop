#!/usr/bin/env bash
# Run from any directory after Lake's pinned mathlib cache is installed.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KiwiLean.Wave13_4
for f in KiwiLean/Wave13_4/*.lean KiwiLean/Wave13_4.lean; do
  lake env lean -j1 -DwarningAsError=true "$f"
done
