#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$(git rev-parse --show-toplevel)"
export PATH="$root/.toolchain/lean-4.35.0-linux/bin:$HOME/.elan/bin:$PATH"
lake build Mathlib.Data.Finset.Pi Mathlib.Data.Fintype.Card \
  Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Tactic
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
sha256sum -c replays/r229-source.sha256
mkdir -p "$cold/KiwiLean/R229"
for f in Basic Drops Nested LogConcave Drops2 Support Lemma3 Assembly Ratio Chain Sign Central Odd Same Different Unimodal Closure Composition Sharp; do
  lean -j1 -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true \
    -o "$cold/KiwiLean/R229/$f.olean" "KiwiLean/R229/$f.lean" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path
pairs = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
reports = dict(pairs)
required = {
    "KiwiLean.R229.card_box", "KiwiLean.R229.rank_compl", "KiwiLean.R229.p_cons",
    "KiwiLean.R229.p_symm", "KiwiLean.R229.D_cons", "KiwiLean.R229.D_cons_Icc",
    "KiwiLean.R229.D_nonneg", "KiwiLean.R229.D_mono", "KiwiLean.R229.F_mul_S1",
    "KiwiLean.R229.F_mul_S2", "KiwiLean.R229.F_mul_shift", "KiwiLean.R229.F_mul_left2",
    "KiwiLean.R229.D_adjacent_cons", "KiwiLean.R229.D_ratio_cons",
    "KiwiLean.R229.D_pos_iff", "KiwiLean.R229.D_lc", "KiwiLean.R229.D_ratio_pair",
    "KiwiLean.R229.D_perm", "KiwiLean.R229.D_ratio_step", "KiwiLean.R229.D_ratio_nested", "KiwiLean.R229.box_inter",
    "KiwiLean.R229.hrank_eq", "KiwiLean.R229.p_gain_upper", "KiwiLean.R229.p_gain_lower",
    "KiwiLean.R229.S_strict_lower", "KiwiLean.R229.S_strict_upper",
    "KiwiLean.R229.S_flat_upper", "KiwiLean.R229.p_step_le_of_not_lower",
    "KiwiLean.R229.hseq_strict_lower", "KiwiLean.R229.hseq_upper_step",
    "KiwiLean.R229.D_ratio_dropSum", "KiwiLean.R229.upperResidual_nonneg_of_nonneg",
    "KiwiLean.R229.upperResidual_pos_of_pos",
    "KiwiLean.R229.D_pos_start", "KiwiLean.R229.dropSum_pos_iff",
    "KiwiLean.R229.Sseq_strict_lower_of_lt_threshold",
    "KiwiLean.R229.Sseq_strict_upper_of_threshold_le", "KiwiLean.R229.Sseq_flat_of_middle",
    "KiwiLean.R229.hseq_strict_lower_of_lt_threshold", "KiwiLean.R229.D_eq_zero_of_deg_lt",
    "KiwiLean.R229.D_eq_zero_of_lt_supportStart", "KiwiLean.R229.p_step_eq_of_middle",
    "KiwiLean.R229.p_mono", "KiwiLean.R229.upperResidual_nonneg_of_nonneg_of_threshold",
    "KiwiLean.R229.upperResidual_pos_of_pos_of_threshold",
    "KiwiLean.R229.hseq_upper_nonpos_of_residual_nonneg",
    "KiwiLean.R229.hseq_strict_upper_of_residual_pos",
    "KiwiLean.R229.odd_central_data", "KiwiLean.R229.hseq_strict_central_odd",
    "KiwiLean.R229.hseq_flat_central_odd", "KiwiLean.R229.hseq_strict_after_flat_central_odd",
    "KiwiLean.R229.supportStart_cap_eq_threshold", "KiwiLean.R229.hseq_flat_of_shared_head",
    "KiwiLean.R229.upperResidual_nonneg_at_shared_head",
    "KiwiLean.R229.upperResidual_nonneg_of_shared_head",
    "KiwiLean.R229.distinct_central_data", "KiwiLean.R229.hseq_central_step_eq_drop_of_distinct",
    "KiwiLean.R229.hseq_strict_central_of_distinct", "KiwiLean.R229.hseq_flat_central_of_distinct",
    "KiwiLean.R229.hseq_strict_upper_of_distinct_flat",
    "KiwiLean.R229.nonincreasing_tail_of_upper", "KiwiLean.R229.strict_tail_of_upper",
    "KiwiLean.R229.nonincreasing_tail_of_odd", "KiwiLean.R229.strict_tail_of_odd",
    "KiwiLean.R229.nonincreasing_tail_of_shared_head", "KiwiLean.R229.strict_tail_of_shared_head",
    "KiwiLean.R229.nonincreasing_tail_of_distinct", "KiwiLean.R229.strict_tail_of_distinct",
    "KiwiLean.R229.exists_unimodal_plateau", "KiwiLean.R229.max_plateau_of_strict_shape",
    "KiwiLean.R229.tailLaws_hseq_of_no_gap", "KiwiLean.R229.exists_hseq_plateau_perm",
    "KiwiLean.R229.exists_hseq_plateau_shared_at", "KiwiLean.R229.exists_hseq_plateau",
    "KiwiLean.R229.hseq_eq_hrank", "KiwiLean.R229.exists_hrank_plateau",
    "KiwiLean.R229.ranked_type_two_unimodal",
    "KiwiLean.R229.card_antidiagonalTuple", "KiwiLean.R229.rank_one_eq_choose",
    "KiwiLean.R229.drop_const_five", "KiwiLean.R229.rankDrop_sharpE_802",
    "KiwiLean.R229.rankDrop_sharpE_803", "KiwiLean.R229.hrank3_inclusion_exclusion",
    "KiwiLean.R229.rankDrop3_sharp_eq_sub", "KiwiLean.R229.rankDrop3_sharp_802",
    "KiwiLean.R229.rankDrop3_sharp_803", "KiwiLean.R229.ranked_type_three_nonunimodal",
    "KiwiLean.R229.r229_ranked_closure",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in pairs:
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
print(f"Checked the complete R229 ranked closure ({len(pairs)} axiom reports): positive type-two unimodality and explicit type-three sharpness.")
PY
python3 replays/check-r229-statements.py
