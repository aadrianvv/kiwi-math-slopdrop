#!/usr/bin/env bash
# Verification-campaign (2026-12) independent replay for Wave 39.8.
#  1. independent_degree_certificate.cpp: re-implementation of the upper-bound certificate,
#     written from the mathematics in PROOF.md (not from the bundled source). Run with the
#     bundled thresholds (must reproduce the bundled stage counts) and with every threshold.
#     THEOREM-CRITICAL cross-check of the upper bound.
#  2. sanity_known_small_n.cpp: the same necessary conditions for general n (all thresholds);
#     for 10 <= n <= 40 the profile count at m = ex(n,C4) (OEIS A006855) must be positive,
#     i.e. the method never excludes an attainable edge count.  SANITY-ONLY.
#  3. independent_polarity_witness.py: rebuilds the 301-edge witness over a different model of
#     GF(8) and checks C4-freeness and that 301 is optimal among 3-vertex deletions of ER_8.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++17 -O2 independent_degree_certificate.cpp -o "$tmp/ic"
g++ -std=c++17 -O2 sanity_known_small_n.cpp -o "$tmp/gen"
"$tmp/ic" 302
"$tmp/ic" 302 all
A=(0 0 1 3 4 6 7 9 11 13 16 18 21 24 27 30 33 36 39 42 46 50 52 56 59 63 67 71 76 80 85 90 92 96 102 106 110 113 117 122 127)
for n in $(seq 10 40); do
  out=$("$tmp/gen" "$n" "${A[$n]}")
  surv=${out##* }
  if [ "$surv" -le 0 ]; then echo "FAIL: method excludes attainable ex($n,C4)=${A[$n]}"; exit 1; fi
done
echo "sanity: for 10<=n<=40 no attainable value ex(n,C4) is excluded"
python3 independent_polarity_witness.py
