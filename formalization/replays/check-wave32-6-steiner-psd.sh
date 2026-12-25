#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$(git rev-parse --show-toplevel)"
export PATH="$root/.toolchain/lean-4.35.0-linux/bin:$HOME/.elan/bin:$PATH"
lake build KiwiLean.Wave32_6SteinerPSD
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
sha256sum -c replays/wave32-6-source.sha256
modules=(
  Wave32_6SteinerSupport/Forcing
  Wave32_6SteinerSupport/PointBlocks
  Wave32_6SteinerSupport/Haven
  Wave32_6SteinerSupport/Upper
  Wave32_6SteinerSupport/Exact
  Wave32_6SteinerSupport/TreewidthLower
  Wave32_6SteinerSupport/TreewidthBags
  Wave32_6SteinerSupport/TreewidthExact
  Wave32_6SteinerPSD
  Wave32_6Closure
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
    "KiwiLean.Wave32_6.Haven.PSD_lower",
    "KiwiLean.Wave32_6.TripleSystem.haven",
    "KiwiLean.Wave32_6.TripleSystem.psd_exact",
    "KiwiLean.Wave32_6.TreeDecomp.haven_bag_lower",
    "KiwiLean.Wave32_6.TripleSystem.treewidth_exact",
    "KiwiLean.Wave32_6.wave32_6_ranked_closure",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in pairs:
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
paths = [Path("KiwiLean/Wave32_6SteinerPSD.lean"), Path("KiwiLean/Wave32_6Closure.lean")]
paths += list(Path("KiwiLean/Wave32_6SteinerSupport").glob("*.lean"))
for path in paths:
    text = path.read_text()
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", text, re.M):
        sys.exit(f"Forbidden placeholder or axiom in {path}")
print(f"Checked the complete Wave 32.6 ranked closure ({len(pairs)} axiom reports).")
PY
