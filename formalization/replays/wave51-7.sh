#!/usr/bin/env bash
# Replay the external premise of KiwiLean.Wave51_7.real_obstruction_of_quarter_obstruction.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
checker="$here/../../results/number-theory-and-additive/wave-51-7-aragao-chapman-ortega-souza-interval-schur/checks/check-interval-schur-quarter.cpp"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
"${CXX:-c++}" -std=c++17 -O3 "$checker" -o "$tmp/replay"
"$tmp/replay" | tee "$tmp/output"
grep -Fq 'UNSAT scaled [4,164]. Integer restrictions 74484; half-grid colorings 10496; quarter-grid completions 0.' "$tmp/output"
