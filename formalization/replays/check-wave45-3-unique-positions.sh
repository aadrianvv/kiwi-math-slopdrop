#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$(git rev-parse --show-toplevel)"
export PATH="$root/.toolchain/lean-4.35.0-linux/bin:$HOME/.elan/bin:$PATH"
lake build KiwiLean.Wave45_3UniquePositions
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
sha256sum -c replays/wave45-3-source.sha256
modules=(
  Wave45_3Support/Witness
  Wave45_3Support/Characterization
  Wave45_3Support/Partition
  Wave45_3Support/CountDP
  Wave45_3Support/Runtime
  Wave45_3UniquePositions
  Wave45_3Closure
)
for f in "${modules[@]}"; do
  mkdir -p "$cold/KiwiLean/$(dirname "$f")"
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
    "KiwiLean.Wave45_3.monotone_position_characterization",
    "KiwiLean.Wave45_3.dp_correct",
    "KiwiLean.Wave45_3.count_unique_positions",
    "KiwiLean.Wave45_3.countRolling_correct",
    "KiwiLean.Wave45_3.countArithmetic_quartic",
    "KiwiLean.Wave45_3.wave45_3_ranked_closure",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in pairs:
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
paths = [Path("KiwiLean/Wave45_3UniquePositions.lean"), Path("KiwiLean/Wave45_3Closure.lean")]
paths += list(Path("KiwiLean/Wave45_3Support").glob("*.lean"))
for path in paths:
    text = path.read_text()
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", text, re.M):
        sys.exit(f"Forbidden placeholder or axiom in {path}")
print(f"Checked the complete Wave 45.3 ranked closure ({len(pairs)} axiom reports).")
PY
