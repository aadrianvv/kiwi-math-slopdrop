set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$(git rev-parse --show-toplevel)"
export PATH="$root/.toolchain/lean-4.35.0-linux/bin:$HOME/.elan/bin:$PATH"
lake build Mathlib.Combinatorics.SimpleGraph.Diam \
  Mathlib.Combinatorics.SimpleGraph.Finite \
  Mathlib.InformationTheory.Hamming \
  Mathlib.Algebra.BigOperators.Field \
  Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Algebra.Order.Archimedean.Real.Basic \
  Mathlib.Algebra.Order.Chebyshev \
  Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity \
  Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring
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
sha256sum -c replays/wave2-5-source.sha256
modules=(Wave2_5CubeGraph Wave2_5Gamma Wave2_5Blocks Wave2_5Local Wave2_5Closure)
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
    "KiwiLean.Wave2_5CubeGraph.regular",
    "KiwiLean.Wave2_5CubeGraph.diameter_family",
    "KiwiLean.Wave2_5Gamma.gamma2_expansion",
    "KiwiLean.Wave2_5Blocks.moment_lower_bound",
    "KiwiLean.Wave2_5Local.normalized_curvature_family",
    "KiwiLean.Wave2_5Local.conjecture_1_9_counterexample_family",
    "KiwiLean.Wave2_5Local.wave2_5_ranked_closure",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in pairs:
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
for module in ["Wave2_5CubeGraph", "Wave2_5Gamma", "Wave2_5Blocks", "Wave2_5Local", "Wave2_5Closure"]:
    path = Path(f"KiwiLean/{module}.lean")
    text = path.read_text()
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", text, re.M):
        sys.exit(f"Forbidden placeholder or axiom in {path}")
print(f"Checked the complete Wave 2.5 ranked closure (5 modules, {len(pairs)} axiom reports).")
PY
