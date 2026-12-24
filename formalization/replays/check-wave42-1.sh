set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$(git rev-parse --show-toplevel)"
export PATH="$root/.toolchain/lean-4.35.0-linux/bin:$HOME/.elan/bin:$PATH"
lake build Mathlib.GroupTheory.Solvable \
  Mathlib.GroupTheory.SpecificGroups.Cyclic \
  Mathlib.GroupTheory.Index Mathlib.Order.Preorder.Finite \
  Mathlib.GroupTheory.QuotientGroup.Simple \
  Mathlib.Order.Atoms.Finite Mathlib.Tactic.FinCases \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity \
  Mathlib.Tactic.Ring Mathlib.Tactic.NormNum \
  Mathlib.Analysis.SpecificLimits.Basic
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
sha256sum -c replays/wave42-1-source.sha256
mkdir -p "$cold/KiwiLean"
for f in Wave42_1 Wave42_1Closure; do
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
    "KiwiLean.Wave42_1.interval_arithmetic",
    "KiwiLean.Wave42_1.solvable_packing",
    "KiwiLean.Wave42_1.ambient_packing",
    "KiwiLean.Wave42_1.exponent_three_obstruction",
    "KiwiLean.Wave42_1.exact_card_translate_packings",
    "KiwiLean.Wave42_1.one_third_is_sharp_for_sets",
    "KiwiLean.Wave42_1.wave42_1_ranked_closure",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in pairs:
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
for path in [Path("KiwiLean/Wave42_1.lean"), Path("KiwiLean/Wave42_1Closure.lean")]:
    text = path.read_text()
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", text, re.M):
        sys.exit(f"Forbidden placeholder or axiom in {path}")
print(f"Checked the complete Wave 42.1 ranked closure ({len(pairs)} axiom reports).")
PY
