#!/usr/bin/env bash
# Run from any directory after Lake's pinned mathlib cache is installed.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KiwiLean.Wave19_1Exact
for f in Wave19_1 Wave19_1Centers Wave19_1Chains Wave19_1Coverage Wave19_1Denominator Wave19_1Lifting Wave19_1Exact; do
  lake env lean -j1 -DwarningAsError=true "KiwiLean/$f.lean"
done
