#!/usr/bin/env bash
# Replay the S0369 digit-box counterexample: density, minimax and the negative answer.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.S0369.Main
lake env lean -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true KiwiLean/S0369/Main.lean | tee -a "$log"
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text()))
required = {
    "KiwiLean.S0369.card_graphPairs_univ",
    "KiwiLean.S0369.graphSum_card_lt",
    "KiwiLean.S0369.variance_bound",
    "KiwiLean.S0369.bad_card_bound",
    "KiwiLean.S0369.good_lower",
    "KiwiLean.S0369.lower_bound",
    "KiwiLean.S0369.fullSum_card_le",
    "KiwiLean.S0369.fullSum_univ_card_le",
    "KiwiLean.S0369.example_rectangle_lower",
    "KiwiLean.S0369.no_uniform_constants",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in reports.items():
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
print("Checked S0369 density, minimax bounds and the unqualified negative answer.")
PY
