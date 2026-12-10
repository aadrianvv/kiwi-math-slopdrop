#!/usr/bin/env bash
# Run after Lake's pinned mathlib cache is installed.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KiwiLean.Wave59_2
lake env lean -j1 -DwarningAsError=true KiwiLean/Wave59_2Core.lean
lake env lean -j1 -DwarningAsError=true KiwiLean/Wave59_2.lean
