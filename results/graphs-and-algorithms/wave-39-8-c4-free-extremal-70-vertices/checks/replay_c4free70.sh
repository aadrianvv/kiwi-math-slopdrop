#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++17 -O3 c4free70_degree_certificate.cpp -o "$tmp/replay"
"$tmp/replay" 302 > "$tmp/log"
diff -u c4free70_degree_certificate.log "$tmp/log"
cat "$tmp/log"
python3 c4free70_polarity_witness.py
