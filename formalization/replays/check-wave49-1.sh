#!/usr/bin/env bash
# Replay the extremal coloopless-paving theorems in Lean.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$1:${LEAN_PATH:-}"
  while IFS= read -r module; do
    mkdir -p "$1/$(dirname "$module")"
    lean -j1 -DwarningAsError=true --root=. -o "$1/$module.olean" "$module.lean"
  done < replays/wave49-1-modules.txt
' bash "$build_dir" | tee "$build_dir/axioms"
python3 - "$build_dir/axioms" <<'PYTHON'
import re,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
for name in ('mem_fromMatroid_bases', 'isBase_toMatroid', 'matroid_roundtrip_blocks', 'actual_min_and_attained', 'minimizing_structure', 'nonbases_two_outside', 'rank3_optimum_structure', 'rank3_optimum_attained', 'rank3_optimum_unique', 'fixed_line_lower', 'equality_two_lines', 'actual_fixed_line', 'rank3_packing_convention', 'rank4_packing_upper', 'rank4_packing_attained'):
    assert f"'KiwiLean.Wave49_1.{name}' depends on axioms:" in s, name
for row in re.findall(r"depends on axioms:\s*\[([^]]*)\]",s):
    assert set(map(str.strip,row.split(","))) <= {"propext","Classical.choice","Quot.sound"}, row
print("Wave 49.1: all headline axiom reports use only standard Lean axioms")
PYTHON
