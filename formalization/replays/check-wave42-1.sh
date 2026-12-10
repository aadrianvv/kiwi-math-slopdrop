#!/usr/bin/env bash
# Run after installing the pinned Lake / mathlib dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KiwiLean.Wave42_1
lake env lean -j1 -DwarningAsError=true KiwiLean/Wave42_1.lean
