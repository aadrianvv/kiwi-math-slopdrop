#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$(git rev-parse --show-toplevel)"
export PATH="$root/.toolchain/lean-4.35.0-linux/bin:$HOME/.elan/bin:$PATH"
lake build KiwiLean.Wave39_8Exact
log="$(mktemp)"
cold="$(mktemp -d)"
trap 'rm -f "$log"; rm -rf "$cold"' EXIT
old=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$cold"
IFS=: read -ra paths <<< "$old"
for path in "${paths[@]}"; do
  [[ "$path" == "$PWD/.lake/build/lib/lean" || "$path" == ".lake/build/lib/lean" ]] && continue
  export LEAN_PATH="$LEAN_PATH:$path"
done
sha256sum -c replays/wave39-8-source.sha256
modules=(
  Wave39_8
  Wave39_8Moments
  Wave39_8Support
  Wave39_8Witness
  Wave39_8AggregateDefect
  Wave39_8CutEight
  Wave39_8Cycle
  Wave39_8Exact
  Wave39_8Closure
)
mkdir -p "$cold/KiwiLean"
for f in "${modules[@]}"; do
  lean -j1 -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true \
    -o "$cold/KiwiLean/$f.olean" "KiwiLean/$f.lean" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path
pairs = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
reports = dict(pairs)
required = {
    "KiwiLean.Wave39_8.ex_70_C4",
    "KiwiLean.Wave39_8.no_surviving_profile",
    "KiwiLean.Wave39_8.cut_eight_impossible",
    "KiwiLean.Wave39_8.witnessGraph_uniqueCommon",
    "KiwiLean.Wave39_8.witnessGraph_card_edges",
    "KiwiLean.Wave39_8.wave39_8_ranked_closure",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in pairs:
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
paths = list(Path("KiwiLean").glob("Wave39_8*.lean"))
for path in paths:
    text = path.read_text()
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", text, re.M):
        sys.exit(f"Forbidden placeholder or axiom in {path}")
print(f"Checked the complete Wave 39.8 ranked closure ({len(pairs)} axiom reports).")
PY
