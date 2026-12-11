#!/usr/bin/env bash
# Replay the sharp random-permutation compression bound in Lean.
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
  done < replays/wave42-6-modules.txt
' bash "$build_dir" | tee "$build_dir/axioms"
python3 - "$build_dir/axioms" <<'PYTHON'
import re,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
expected=("worstMean_order","no_uniform_sqrt_ratio_bound","worstMean_tendsto_one",
          "compression_norm_of_high_rank","compressionMatrix_eq_matrix_product","compressionMatrix_norm","matrixWorst_order")
for m in expected:
    assert f"'KiwiLean.Wave42_6.{m}' depends on axioms:" in s, m
for row in re.findall(r"depends on axioms:\s*\[([^]]*)\]",s):
    assert set(map(str.strip,row.split(","))) <= {"propext","Classical.choice","Quot.sound"}, row
print("W42.6: all seven headline axiom reports use only standard Lean axioms")
PYTHON
