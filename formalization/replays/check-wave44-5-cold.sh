#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$(git rev-parse --show-toplevel)"
export PATH="$root/.toolchain/lean-4.35.0-linux/bin:$HOME/.elan/bin:$PATH"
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
sha256sum -c replays/wave44-5-cold-source.sha256
while IFS= read -r module; do
  mkdir -p "$cold/$(dirname "$module")"
  lean -j1 -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true \
    -o "$cold/$module.olean" "$module.lean" | tee -a "$log"
done < replays/wave44-5-cold-modules.txt
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path
pairs = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
reports = dict(pairs)
required = {
    "KiwiLean.Wave44_5.unbordered_limiting_probability_transcendental_direct",
    "KiwiLean.Wave44_5.every_regular_point_transcendental_direct",
    "KiwiLean.Wave44_5.fullExtension_meromorphic",
    "KiwiLean.Wave44_5.fullExtension_exact_poles",
    "KiwiLean.Wave44_5.natural_boundary",
    "KiwiLean.Wave44_5.wordSeries_not_dfinite",
    "KiwiLean.Wave44_5.wave44_5_ranked_closure",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in pairs:
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")

def code_only(text):
    out = []
    i = 0
    depth = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            i += 1
    return re.sub(r"--[^\n]*", "", "".join(out))

for line in Path("replays/wave44-5-cold-modules.txt").read_text().splitlines():
    path = Path(line + ".lean")
    text = code_only(path.read_text())
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", text, re.M):
        sys.exit(f"Forbidden placeholder or axiom in {path}")
print(f"Checked the complete Wave 44.5 ranked closure ({len(pairs)} axiom reports).")
PY
