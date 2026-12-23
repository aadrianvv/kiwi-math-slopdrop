#!/usr/bin/env bash
# Replay the checked R229 foundation: the box model and its rank-number facts.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.R229.Basic KiwiLean.R229.Drops KiwiLean.R229.Nested KiwiLean.R229.LogConcave KiwiLean.R229.Drops2 KiwiLean.R229.Support KiwiLean.R229.Lemma3 KiwiLean.R229.Assembly KiwiLean.R229.Ratio
lake env lean -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true KiwiLean/R229/Basic.lean | tee -a "$log"
lake env lean -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true KiwiLean/R229/Drops.lean | tee -a "$log"
lake env lean -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true KiwiLean/R229/Nested.lean | tee -a "$log"
lake env lean -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true KiwiLean/R229/LogConcave.lean | tee -a "$log"
lake env lean -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true KiwiLean/R229/Drops2.lean | tee -a "$log"
lake env lean -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true KiwiLean/R229/Support.lean | tee -a "$log"
lake env lean -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true KiwiLean/R229/Lemma3.lean | tee -a "$log"
lake env lean -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true KiwiLean/R229/Assembly.lean | tee -a "$log"
lake env lean -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true KiwiLean/R229/Ratio.lean | tee -a "$log"
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text()))
required = {
    "KiwiLean.R229.card_box",
    "KiwiLean.R229.rank_eq_zero_of_lt",
    "KiwiLean.R229.sum_compl",
    "KiwiLean.R229.rank_compl",
    "KiwiLean.R229.p_cons",
    "KiwiLean.R229.p_symm",
    "KiwiLean.R229.isum_rdrop",
    "KiwiLean.R229.D_cons",
    "KiwiLean.R229.D_cons_Icc",
    "KiwiLean.R229.D_nonneg",
    "KiwiLean.R229.D_mono",
    "KiwiLean.R229.F_le",
    "KiwiLean.R229.F_mul_left_Icc",
    "KiwiLean.R229.F_mul_right_Icc",
    "KiwiLean.R229.F_mul_S1",
    "KiwiLean.R229.F_mul_S2",
    "KiwiLean.R229.F_mul_desc",
    "KiwiLean.R229.F_mul_shift",
    "KiwiLean.R229.F_mul_shift_Icc",
    "KiwiLean.R229.F_mul_left2",
    "KiwiLean.R229.D_adjacent_cons",
    "KiwiLean.R229.D_ratio_sliding",
    "KiwiLean.R229.D_ratio_expanding",
    "KiwiLean.R229.D_ratio_transition_lo",
    "KiwiLean.R229.D_ratio_transition_mid",
    "KiwiLean.R229.D_ratio_transition_hi",
    "KiwiLean.R229.D_ratio_cons",
    "KiwiLean.R229.D_cons_lo_sliding",
    "KiwiLean.R229.D_cons_lo_sliding_succ",
    "KiwiLean.R229.D_cons_lo_expanding",
    "KiwiLean.R229.D_cons_lo_expanding_succ",
    "KiwiLean.R229.D_pos_iff",
    "KiwiLean.R229.D_lc",
    "KiwiLean.R229.D_ratio_pair_aux",
    "KiwiLean.R229.D_ratio_pair",
    "KiwiLean.R229.box_inter",
    "KiwiLean.R229.hrank_eq",
    "KiwiLean.R229.p_gain_upper",
    "KiwiLean.R229.p_gain_lower",
    "KiwiLean.R229.p_perm",
    "KiwiLean.R229.nint_perm",
    "KiwiLean.R229.D_perm",
    "KiwiLean.R229.D_ratio_step",
    "KiwiLean.R229.D_add_pos",
    "KiwiLean.R229.S_step_lower",
    "KiwiLean.R229.S_step_upper",
    "KiwiLean.R229.S_strict_lower",
    "KiwiLean.R229.S_strict_upper",
    "KiwiLean.R229.S_flat_upper",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in reports.items():
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
print("Checked the R229 foundation: box model, rank numbers, symmetry, drop recursion, nested-box comparison, Lemma 3 (nonnegativity, support and log-concavity of the truncated drops) and the assembly inputs (box intersection, the additive-completion formula, the two gain formulas and the shape of the summed rank numbers of §4, the sliding bound of Lemma 4 and the complete ratio comparison (4) of Lemma 4 for a single-coordinate pair, the permutation symmetry of the drops, and the single-coordinate ratio comparison at an arbitrary coordinate).")
PY
