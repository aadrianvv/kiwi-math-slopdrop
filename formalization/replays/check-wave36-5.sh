set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$(git rev-parse --show-toplevel)"
export PATH="$root/.toolchain/lean-4.35.0-linux/bin:$HOME/.elan/bin:$PATH"
lake build Mathlib.Algebra.Order.Chebyshev \
  Mathlib.Analysis.InnerProductSpace.Projection.Submodule \
  Mathlib.Analysis.InnerProductSpace.PiL2 \
  Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho \
  Mathlib.InformationTheory.Hamming \
  Mathlib.Combinatorics.SimpleGraph.Diam \
  Mathlib.Combinatorics.SimpleGraph.Walk.Maps \
  Mathlib.Order.Hom.Set Mathlib.Order.Fin.Basic \
  Mathlib.Algebra.BigOperators.Intervals \
  Mathlib.Data.Int.Interval Mathlib.Data.Finset.Max Mathlib.Tactic.Lift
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
sha256sum -c replays/wave36-5-source.sha256
modules=(
  Wave36_5Path
  Wave36_5Induction
  Wave36_5Inversions
  Wave36_5
  Wave36_5Kendall
  Wave36_5Hilbert
  Wave36_5Lower
  Wave36_5Metric
  Wave36_5Orbit
  Wave36_5Optimal
  Wave36_5Similarity
  Wave36_5Sharp
  Wave36_5Closure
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
    "KiwiLean.Wave36_5.InversionBound.sharp_gap_ratio",
    "KiwiLean.Wave36_5Induction.interchange_poincare",
    "KiwiLean.Wave36_5Hilbert.poincare_rigidity",
    "KiwiLean.Wave36_5Lower.sharp_distortion_lower",
    "KiwiLean.Wave36_5Similarity.optimal_unnormalized_similarity",
    "KiwiLean.Wave36_5Sharp.sharp_distortion_and_similarity",
    "KiwiLean.Wave36_5Closure.rankedTarget_eq_target",
    "KiwiLean.Wave36_5Closure.normalized_distortion",
    "KiwiLean.Wave36_5Closure.target_le_distortion",
    "KiwiLean.Wave36_5Closure.optimal_distortion_iff",
    "KiwiLean.Wave36_5Closure.wave36_5_ranked_closure",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in pairs:
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
modules = [
    "Wave36_5Path", "Wave36_5Induction", "Wave36_5Inversions", "Wave36_5",
    "Wave36_5Kendall", "Wave36_5Hilbert", "Wave36_5Lower", "Wave36_5Metric",
    "Wave36_5Orbit", "Wave36_5Optimal", "Wave36_5Similarity", "Wave36_5Sharp",
    "Wave36_5Closure",
]
for module in modules:
    path = Path(f"KiwiLean/{module}.lean")
    text = path.read_text()
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", text, re.M):
        sys.exit(f"Forbidden placeholder or axiom in {path}")
print(f"Checked the complete Wave 36.5 ranked closure ({len(modules)} modules, {len(pairs)} axiom reports).")
PY
