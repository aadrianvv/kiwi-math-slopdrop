#!/usr/bin/env bash
# Replay the checked R229 foundation: the box model and its rank-number facts.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.R229.Basic KiwiLean.R229.Drops KiwiLean.R229.Nested
lake env lean -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true KiwiLean/R229/Basic.lean | tee -a "$log"
lake env lean -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true KiwiLean/R229/Drops.lean | tee -a "$log"
lake env lean -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true KiwiLean/R229/Nested.lean | tee -a "$log"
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
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in reports.items():
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
print("Checked the R229 foundation: box model, rank numbers, symmetry, drop recursion and the nested-box comparison.")
PY
