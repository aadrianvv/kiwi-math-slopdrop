#!/bin/bash
# Baseline replay sweep: run every bundled Python check once, with no arguments, from its
# own directory, with a per-script time limit. Records exit code, path, seconds and the
# last output line. Exit code 0 means "ran to completion", not "the claim is verified".
# Usage (from the repository root):  bash review/tools/replay_all.sh [OUT.tsv] [LIMIT_SECONDS]
set -u
ROOT=$(git rev-parse --show-toplevel) || exit 1
OUT=${1:-$ROOT/review/replay-baseline.tsv}
LIMIT=${2:-150}
cd "$ROOT" || exit 1
LOGS=$(mktemp -d)
printf "exit\tscript\tseconds\tlast_line\n" > "$OUT"
find . -name '*.py' -not -path './.git/*' -not -path './.claude/*' -not -path './review/*' | sort | while read -r f; do
  log="$LOGS/$(echo "$f" | tr '/' '_').log"
  start=$(date +%s)
  ( cd "$(dirname "$f")" && timeout "$LIMIT" python3 "$(basename "$f")" > "$log" 2>&1 < /dev/null )
  rc=$?
  printf "%s\t%s\t%s\t%s\n" "$rc" "${f#./}" "$(( $(date +%s) - start ))" "$(tail -1 "$log" | cut -c1-160 | tr '\t' ' ')" >> "$OUT"
done
echo "wrote $OUT; logs in $LOGS"
