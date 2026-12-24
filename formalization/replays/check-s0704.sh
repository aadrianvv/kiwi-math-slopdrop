set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$(git rev-parse --show-toplevel)"
export PATH="$root/.toolchain/lean-4.35.0-linux/bin:$HOME/.elan/bin:$PATH"
lake build Mathlib.LinearAlgebra.Matrix.Notation Mathlib.Data.Matrix.Mul \
  Mathlib.Algebra.BigOperators.Field Mathlib.Tactic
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
sha256sum -c replays/s0704-source.sha256
mkdir -p "$cold/KiwiLean/S0704"
for f in Basic Closure; do
  lean -j1 -DwarningAsError=true --error=hasSorry -Dpp.fullNames=true \
    -o "$cold/KiwiLean/S0704/$f.olean" "KiwiLean/S0704/$f.lean" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path
pairs = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
reports = dict(pairs)
required = {
    "KiwiLean.S0704.M_mul_zeta",
    "KiwiLean.S0704.zeta_mul_M",
    "KiwiLean.S0704.Pnum_positive",
    "KiwiLean.S0704.Pnum_rowSums",
    "KiwiLean.S0704.downward_scaled",
    "KiwiLean.S0704.upward_scaled",
    "KiwiLean.S0704.stochastic_scaled",
    "KiwiLean.S0704.P_positive",
    "KiwiLean.S0704.P_rowStochastic",
    "KiwiLean.S0704.downward_P",
    "KiwiLean.S0704.upward_P",
    "KiwiLean.S0704.stochastic_P",
    "KiwiLean.S0704.proj_monotone",
    "KiwiLean.S0704.diamondObstruction_le",
    "KiwiLean.S0704.obstruction_P",
    "KiwiLean.S0704.not_realizable",
    "KiwiLean.S0704.card_state",
    "KiwiLean.S0704.s0704_ranked_closure",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in pairs:
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
for path in Path("KiwiLean/S0704").glob("*.lean"):
    text = path.read_text()
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", text, re.M):
        sys.exit(f"Forbidden placeholder or axiom in {path}")
print(f"Checked the complete S0704 ranked closure ({len(pairs)} axiom reports).")
PY
