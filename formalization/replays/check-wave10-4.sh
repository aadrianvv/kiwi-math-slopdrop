set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$(git rev-parse --show-toplevel)"
export PATH="$root/.toolchain/lean-4.35.0-linux/bin:$HOME/.elan/bin:$PATH"
lake build Mathlib.Algebra.Order.Archimedean.Real.Basic \
  Mathlib.Algebra.Field.ZMod Mathlib.LinearAlgebra.Matrix.ToLinearEquiv \
  Mathlib.RingTheory.MvPolynomial.Basic Mathlib.Algebra.MvPolynomial.Basic \
  Mathlib.Algebra.CharP.Lemmas Mathlib.RingTheory.Ideal.Quotient.Operations \
  Mathlib.LinearAlgebra.Matrix.Permanent \
  Mathlib.LinearAlgebra.Matrix.NonsingularInverse \
  Mathlib.Data.ZMod.Basic Mathlib.Tactic.FinCases \
  Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Tactic.Linarith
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
sha256sum -c replays/wave10-4-source.sha256
mkdir -p "$cold/KiwiLean"
for f in Wave10_4 Wave10_4Closure; do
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
    "KiwiLean.Wave10_4.degree_at_last",
    "KiwiLean.Wave10_4.dense_counterexample",
    "KiwiLean.Wave10_4.arbitrarily_dense_counterexamples",
    "KiwiLean.Wave10_4.wave10_4_ranked_closure",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in pairs:
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
for path in [Path("KiwiLean/Wave10_4.lean"), Path("KiwiLean/Wave10_4Closure.lean")]:
    text = path.read_text()
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", text, re.M):
        sys.exit(f"Forbidden placeholder or axiom in {path}")
print(f"Checked the complete Wave 10.4 ranked closure ({len(pairs)} axiom reports).")
PY
