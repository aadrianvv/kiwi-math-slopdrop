set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$(git rev-parse --show-toplevel)"
export PATH="$root/.toolchain/lean-4.35.0-linux/bin:$HOME/.elan/bin:$PATH"
lake build Mathlib.Analysis.Convex.SimplicialComplex.Basic \
  Mathlib.Analysis.Convex.Combination Mathlib.Data.ZMod.Basic \
  Mathlib.Algebra.Group.TypeTags.Finite Mathlib.Data.Fintype.Pi \
  Mathlib.Algebra.Group.TypeTags.Basic \
  Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.GroupTheory.Exponent Mathlib.Tactic.NormNum \
  Mathlib.Tactic.Positivity Mathlib.Tactic.Abel Mathlib.Tactic.Push \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith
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
sha256sum -c replays/wave19-1-source.sha256
modules=(
  Wave19_1 Wave19_1Centers Wave19_1Chains Wave19_1Coverage
  Wave19_1Denominator Wave19_1Lifting Wave19_1Exact Wave19_1Closure
)
mkdir -p "$cold/KiwiLean"
for f in "${modules[@]}"; do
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
    "KiwiLean.Wave19_1.triangulation_denominator_necessary",
    "KiwiLean.Wave19_1.ordinary_denominator_iff",
    "KiwiLean.Wave19_1.regular_denominator_iff",
    "KiwiLean.Wave19_1.least_triangulationDenominator",
    "KiwiLean.Wave19_1.elementaryRegular_exponent",
    "KiwiLean.Wave19_1.stapledon_unbounded_denominator_ratio",
    "KiwiLean.Wave19_1.wave19_1_ranked_closure",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in pairs:
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
modules = [
    "Wave19_1", "Wave19_1Centers", "Wave19_1Chains", "Wave19_1Coverage",
    "Wave19_1Denominator", "Wave19_1Lifting", "Wave19_1Exact", "Wave19_1Closure",
]
for module in modules:
    path = Path(f"KiwiLean/{module}.lean")
    text = path.read_text()
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", text, re.M):
        sys.exit(f"Forbidden placeholder or axiom in {path}")
print(f"Checked the complete Wave 19.1 ranked closure ({len(modules)} modules, {len(pairs)} axiom reports).")
PY
