#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$(git rev-parse --show-toplevel)"
export PATH="$root/.toolchain/lean-4.35.0-linux/bin:$HOME/.elan/bin:$PATH"
lake build Mathlib.Data.Nat.Choose.Vandermonde \
  Mathlib.Data.Nat.Choose.Cast \
  Mathlib.Algebra.Order.BigOperators.Ring.Finset \
  Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.Linarith \
  Mathlib.Tactic.Positivity \
  Mathlib.Tactic.Ring \
  Mathlib.Tactic.NormNum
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
sha256sum -c replays/wave59-2-source.sha256
mkdir -p "$cold/KiwiLean"
for f in Wave59_2Core Wave59_2 Wave59_2Closure; do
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
    "KiwiLean.Wave59_2.chooseEval_injective",
    "KiwiLean.Wave59_2.nestedCoeff_evaluates",
    "KiwiLean.Wave59_2.nestedCoeff_logConcave",
    "KiwiLean.Wave59_2.nested_binomial_coefficients",
    "KiwiLean.Wave59_2.nestedCoeff_unique",
    "KiwiLean.Wave59_2.nestedCoeff_integral",
    "KiwiLean.Wave59_2.wave59_2_ranked_closure",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in pairs:
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
for path in [Path("KiwiLean/Wave59_2Core.lean"), Path("KiwiLean/Wave59_2.lean"), Path("KiwiLean/Wave59_2Closure.lean")]:
    text = path.read_text()
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", text, re.M):
        sys.exit(f"Forbidden placeholder or axiom in {path}")
print(f"Checked the complete Wave 59.2 ranked closure ({len(pairs)} axiom reports).")
PY
