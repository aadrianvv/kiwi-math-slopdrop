#!/usr/bin/env bash
# Run from any directory after Lake's pinned mathlib cache is installed.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build KiwiLean.P1aPrimePartitions KiwiLean.P1aSupport.P1aMatchingGadget
for f in KiwiLean/P1aSupport/*.lean; do
  lake env lean -j1 -DwarningAsError=true "$f"
done
lake env lean -j1 -DwarningAsError=true KiwiLean/P1aPrimePartitions.lean
