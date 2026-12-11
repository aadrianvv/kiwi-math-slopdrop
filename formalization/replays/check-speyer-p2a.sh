#!/usr/bin/env bash
# Run from any directory with the pinned Lean and mathlib environment.
set -euo pipefail
cd "$(dirname "$0")/.."
lake --wfail build KiwiLean.SpeyerP2aFull
lake env lean -j1 -DwarningAsError=true KiwiLean/SpeyerP2aFull.lean
