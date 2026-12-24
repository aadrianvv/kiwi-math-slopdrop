#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake build Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Data.Fintype.Card \
  Mathlib.Data.Fin.SuccPred Mathlib.Data.Fin.Tuple.Basic Mathlib.Tactic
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
sha256sum -c replays/s0369-source.sha256
mkdir -p "$cold/KiwiLean/S0369"
for f in Main Aspect Closure; do
  lean -j1 -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true \
    -o "$cold/KiwiLean/S0369/$f.olean" "KiwiLean/S0369/$f.lean" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path
pairs = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
reports = dict(pairs)
required = {
    "KiwiLean.S0369.card_graphPairs_univ", "KiwiLean.S0369.graphSum_card_lt",
    "KiwiLean.S0369.variance_bound", "KiwiLean.S0369.bad_card_bound",
    "KiwiLean.S0369.good_lower", "KiwiLean.S0369.lower_bound",
    "KiwiLean.S0369.fullSum_card_le", "KiwiLean.S0369.fullSum_univ_card_le",
    "KiwiLean.S0369.example_rectangle_lower", "KiwiLean.S0369.no_uniform_constants",
    "KiwiLean.S0369.card_allA", "KiwiLean.S0369.card_allB",
    "KiwiLean.S0369.card_edges_ge", "KiwiLean.S0369.card_prodSum",
    "KiwiLean.S0369.prodSum_card_lt", "KiwiLean.S0369.bigRows_card",
    "KiwiLean.S0369.bigCols_card", "KiwiLean.S0369.slice_lower",
    "KiwiLean.S0369.fullRect_lower", "KiwiLean.S0369.density_ge",
    "KiwiLean.S0369.aspect_ratio_failure", "KiwiLean.S0369.genericFullSum_card_le",
    "KiwiLean.S0369.s0369_arbitrary_triple_upper", "KiwiLean.S0369.no_uniform_constants_density",
    "KiwiLean.S0369.lower_bound_strong", "KiwiLean.S0369.aspect_ratio_failure_divergent",
    "KiwiLean.S0369.ranked_lower_example", "KiwiLean.S0369.ranked_lower_example_one",
    "KiwiLean.S0369.ranked_lower_example_all", "KiwiLean.S0369.s0369_arbitrary_triple_upper_rectangles",
    "KiwiLean.S0369.s0369_minimax_closure", "KiwiLean.S0369.s0369_ranked_closure",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in pairs:
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
print(f"Checked the complete S0369 ranked closure ({len(pairs)} axiom reports).")
PY
