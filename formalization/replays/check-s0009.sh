#!/usr/bin/env bash
# Strict replay of both Shi–Tóth theorems and their full dependency closure.
set -euo pipefail
cd "$(dirname "$0")/.."
mapfile -t modules < replays/s0009-modules.txt
lake build KiwiLean.S0009.FavouriteSites
exec lake env bash -euc '
  for mod in "$@"; do
    lean -j1 -DwarningAsError=true --error=hasSorry "${mod//./\/}.lean"
  done
  leanchecker --fresh --verbose KiwiLean.S0009.FavouriteSites
' replay "${modules[@]}"
