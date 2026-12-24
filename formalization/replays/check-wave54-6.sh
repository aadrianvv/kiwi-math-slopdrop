set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$(git rev-parse --show-toplevel)"
export PATH="$root/.toolchain/lean-4.35.0-linux/bin:$HOME/.elan/bin:$PATH"
lake build Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Finset.Card \
  Mathlib.Basic.Real.Basic Mathlib.Tactic.Linarith \
  Mathlib.Analysis.Convex.KreinMilman Mathlib.Analysis.Convex.Topology \
  Mathlib.Data.Finset.Max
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
sha256sum -c replays/wave54-6-source.sha256
mkdir -p "$cold/KiwiLean"
for f in Wave54_6 Wave54_6Closure; do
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
    "KiwiLean.Wave54_6.value_bounds",
    "KiwiLean.Wave54_6.greedy",
    "KiwiLean.Wave54_6.minimax_isValue",
    "KiwiLean.Wave54_6.exposed_maximum_reward_optimal",
    "KiwiLean.Wave54_6.every_exposed_red_is_optimal",
    "KiwiLean.Wave54_6.exposed_maximum_own_reward_optimal",
    "KiwiLean.Wave54_6.legal_move_loss_bounds",
    "KiwiLean.Wave54_6.wave54_6_general_ranked_closure",
    "KiwiLean.Wave54_6.every_exposed_red_own_reward_optimal",
    "KiwiLean.Wave54_6.wave54_6_ranked_closure",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in pairs:
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
for path in [Path("KiwiLean/Wave54_6.lean"), Path("KiwiLean/Wave54_6Closure.lean")]:
    text = path.read_text()
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", text, re.M):
        sys.exit(f"Forbidden placeholder or axiom in {path}")
print(f"Checked the complete Wave 54.6 ranked closure ({len(pairs)} axiom reports).")
PY
