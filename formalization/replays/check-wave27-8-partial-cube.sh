#!/usr/bin/env bash
# Run after Lake's pinned mathlib cache is installed.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KiwiLean.Wave27_8PartialCube
lake env lean -j1 -DwarningAsError=true KiwiLean/Wave27_8PartialCube.lean
