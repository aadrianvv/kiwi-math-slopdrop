set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake build KiwiLean.S0714.Final
cold=$(mktemp -d)
log=$(mktemp)
trap 'rm -rf "$cold"; rm -f "$log"' EXIT
old=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$cold"
IFS=: read -ra paths <<< "$old"
for path in "${paths[@]}"; do
  [[ "$path" == "$PWD/.lake/build/lib/lean" || "$path" == ".lake/build/lib/lean" ]] && continue
  export LEAN_PATH="$LEAN_PATH:$path"
done
sha256sum -c replays/s0714-source.sha256
mkdir -p "$cold/KiwiLean/S0714"
modules=(Basic Grid Request Combinatorics Threshold Interior Conflicts Sign Propagation Entrance Cardinality Upper Cover Block Dimension Diamond Final)
for module in "${modules[@]}"; do
  lean -j1 -DwarningAsError=true --error=hasSorry \
    -o "$cold/KiwiLean/S0714/$module.olean" "KiwiLean/S0714/$module.lean" 2>&1 | tee -a "$log"
done
lean -j1 -DwarningAsError=true --error=hasSorry checks/S0714Audit.lean 2>&1 | tee -a "$log"
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text()
expected = re.findall(r"^#print axioms (\S+)", Path("checks/S0714Audit.lean").read_text(), re.M)
reports = {}
for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", log):
    reports[name] = {x.strip() for x in axioms.split(",") if x.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
    reports[name] = set()
allowed = {"propext", "Classical.choice", "Quot.sound"}
required = {
    "KiwiLean.S0714.s0714_ranked_closure",
    "KiwiLean.S0714.isDimension_grid",
    "KiwiLean.S0714.blockDimensionLe_grid",
    "KiwiLean.S0714.le_of_hasRealizer",
    "KiwiLean.S0714.biconnected_subset_base_or_diamond",
}
missing = (set(expected) | required) - reports.keys()
if missing:
    raise SystemExit(f"Missing axiom reports for {sorted(missing)}")
for name in set(expected) | required:
    extra = reports[name] - allowed
    if extra:
        raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
print(f"S0714 checked using only the standard axioms ({len(expected)} reports)")
PY
