#!/bin/bash
# Reruns every computation used in STATUS.md, Theorem 2.  Needs g++ and python3.
# Memory: each run stays well under 1.5 GB (enforced by ulimit). Total time: roughly 1-2 hours
# on one core, dominated by the three runs whose generator set is the 16,175,190 shifted up-sets on 8 points.
set -e
cd "$(dirname "$0")"
g++ -O2 -march=native -o ./verify_bin verify.cpp
ulimit -v 1500000
echo "# self-test: corrupted best value must be detected (expect violations>0)"
python3 box.py 7 3 3 | MUTATION_TEST=1 ./verify_bin 7 3 2 | tail -1 || true
echo "# Part 1 (all alphabets >= 2): pairs (m,r), r>=2, r+3<=m<=9"
for mr in "5 2" "6 2" "6 3" "7 2" "7 3" "7 4" "8 2" "8 3" "8 4" "8 5" "9 3" "9 4" "9 5" "9 6" "9 2"; do
  set -- $mr; python3 box.py $1 $2 2 | nice ./verify_bin $1 $2 1; done
echo "# Part 2 (all alphabets >= 3): pairs (m,r), r>=2, r+4<=m<=10  [(10,2) has an empty box]"
python3 box.py 10 2 3 | wc -l
for mr in "6 2" "7 2" "7 3" "8 2" "8 3" "8 4" "9 3" "9 4" "9 5" "10 4" "10 5" "10 6" "9 2" "10 3"; do
  set -- $mr; python3 box.py $1 $2 3 | nice ./verify_bin $1 $2 2; done
