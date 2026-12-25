#!/bin/sh
# Rebuilds and reruns every computer check. Usage: sh run.sh [build directory]
# Expected: every program prints VERIFIED; total CPU time about ten minutes.
D=$(cd "$(dirname "$0")" && pwd); B=${1:-$(mktemp -d)}; set -e
g++ -O2 -std=c++17 -w -o "$B/lemmas" "$D/lemmas.cpp"; g++ -O2 -std=c++17 -w -o "$B/engine" "$D/engine.cpp"
"$B/lemmas"
echo "engine B (0.08 <= r <= sqrt3/6)";      "$B/engine" B 0.08 0.2886751346 0.0001 0 0.04
echo "engine A (sqrt3/6 <= r <= 0.31)";      "$B/engine" A 0.2886751345 0.31 0.00001 0.05 0.05
echo "engine A (0.31 <= r <= 0.3801)";       "$B/engine" A 0.31 0.3801 0.00001 0.05 0.05
