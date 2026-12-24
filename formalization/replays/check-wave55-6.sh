set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$(git rev-parse --show-toplevel)"
export PATH="$root/.toolchain/lean-4.35.0-linux/bin:$HOME/.elan/bin:$PATH"
lake build Mathlib.Data.List.Basic \
  Mathlib.Algebra.BigOperators.Group.List.Basic \
  Mathlib.Data.List.OfFn Mathlib.Data.Nat.Pairing \
  Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.Order.Ring.Abs \
  Mathlib.Algebra.BigOperators.Finsupp.Basic \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Tactic.Ring Mathlib.Tactic.Linarith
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
sha256sum -c replays/wave55-6-source.sha256
mkdir -p "$cold/KiwiLean"
for f in Wave55_6 Wave55_6Closure; do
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
    "KiwiLean.Wave55_6.baseline_absorb_one",
    "KiwiLean.Wave55_6.baseline_absorb_repeated",
    "KiwiLean.Wave55_6.late_digit_dominates",
    "KiwiLean.Wave55_6.encode_late_agreement",
    "KiwiLean.Wave55_6.encode_support_cutoff",
    "KiwiLean.Wave55_6.canceled_token_absorption",
    "KiwiLean.Wave55_6.integer_sumset_spectrum",
    "KiwiLean.Wave55_6.wave55_6_ranked_closure",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in pairs:
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
for path in [Path("KiwiLean/Wave55_6.lean"), Path("KiwiLean/Wave55_6Closure.lean")]:
    text = path.read_text()
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", text, re.M):
        sys.exit(f"Forbidden placeholder or axiom in {path}")
print(f"Checked the complete Wave 55.6 ranked closure ({len(pairs)} axiom reports).")
PY
