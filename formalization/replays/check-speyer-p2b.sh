#!/usr/bin/env bash
# Run from any directory after Lake's pinned mathlib cache is installed.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KiwiLean.SpeyerP2bFull:olean
lake env lean -j1 -DwarningAsError=true KiwiLean/SpeyerP2bFull.lean
