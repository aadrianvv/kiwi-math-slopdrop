set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$(git rev-parse --show-toplevel)"
export PATH="$root/.toolchain/lean-4.35.0-linux/bin:$PATH"
lake build Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Algebra.BigOperators.Fin Mathlib.Basic.Real.Basic \
  Mathlib.Algebra.Order.Archimedean.Real.Basic \
  Mathlib.Data.Finset.Card Mathlib.Data.Fintype.Sigma \
  Mathlib.Data.Fintype.CardEmbedding Mathlib.Data.Fintype.Pi \
  Mathlib.Data.Fintype.Prod Mathlib.Data.Fin.VecNotation \
  Mathlib.GroupTheory.Perm.Sign Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum \
  Mathlib.Tactic.Positivity Mathlib.Tactic.Push \
  Mathlib.Tactic.Ring Mathlib.Tactic.FinCases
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
sha256sum -c replays/wave4-3-source.sha256
modules=(Wave4_3 Wave4_3Bridge Wave4_3Closure)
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
    "KiwiLean.Wave4_3.MassTree.q_le_half",
    "KiwiLean.Wave4_3.Bridge.q_semantics",
    "KiwiLean.Wave4_3.Bridge.Host.density_le",
    "KiwiLean.Wave4_3.Bridge.unrestricted_half",
    "KiwiLean.Wave4_3.Bridge.topological_tail_upper",
    "KiwiLean.Wave4_3.Bridge.topological_tail_lower",
    "KiwiLean.Wave4_3.Bridge.wave4_3_ranked_closure",
}
if missing := required - reports.keys():
    sys.exit(f"Missing axiom reports: {sorted(missing)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in pairs:
    if bad := {a.strip() for a in raw.split(",") if a.strip()} - allowed:
        sys.exit(f"{name}: unexpected axioms {sorted(bad)}")
for module in ["Wave4_3", "Wave4_3Bridge", "Wave4_3Closure"]:
    path = Path(f"KiwiLean/{module}.lean")
    text = path.read_text()
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", text, re.M):
        sys.exit(f"Forbidden placeholder or axiom in {path}")
print(f"Checked the complete Wave 4.3 ranked closure (3 modules, {len(pairs)} axiom reports).")
PY
