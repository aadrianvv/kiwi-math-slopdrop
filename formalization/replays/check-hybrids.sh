#!/usr/bin/env bash
# Replay the exact finite premises. The Lean proof replay is a separate step.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

schur=results/number-theory-and-additive/wave-51-7-aragao-chapman-ortega-souza-interval-schur/checks
bash formalization/replays/wave51-7.sh
python3 "$schur/check-interval-schur-lower.py"
bash results/graphs-and-algorithms/wave-39-8-c4-free-extremal-70-vertices/checks/replay_c4free70.sh

trees=results/graphs-and-algorithms/wave-59-7-tree-diameter-distance-query-optimality-counterexample/checks
python3 "$trees/tree-diameter-edge-replay.py"
g++ -std=c++17 -O3 "$trees/tree-diameter-n7-without-symmetry.cpp" -o "$work/tree7"
"$work/tree7" 8 | tee "$work/tree7.log"
awk '$1==8 && $4==0 {lose++} $1==9 && $4==1 {win++} END {exit !(lose>=1 && win==6)}' "$work/tree7.log"

g++ -std=c++17 -O3 formalization/replay/wave12_2.cpp -o "$work/fixed"
"$work/fixed"
python3 formalization/replay/wave50_3.py results/algebra-and-coding/wave-50-3-xu-yan-t-eight-squares/checks/rank-eight-certificate.json

python3 results/enumerative-combinatorics/wave-44-3-gaussian-quotient-counterexamples/checks/verify_strict_certificate.py

# This companion is not a second primary-result count.
python3 results/algebra-and-coding/wave-38-1-medial-magma-matching-counterexample/checks/medial_magma_matching.py 3

andrews=results/number-theory-and-additive/audit-1-1-andrews-el-bachraoui-open-problem-1/checks
python3 "$andrews/analytic-andrews-finite-lean-mirror.py"
python3 "$andrews/analytic-andrews-constants.py"
python3 "$andrews/analytic-andrews-source-crosscheck.py"

python3 -I self-posed/audit-c3-closed-neighborhood-maxima-sharp-constant/checks/verify.py
