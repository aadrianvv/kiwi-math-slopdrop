#!/usr/bin/env bash
# Replay the two word-tree enumeration formulas in Lean.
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
  done < replays/wave53-1-modules.txt
' bash "$build_dir" | tee "$build_dir/axioms"
python3 - "$build_dir/axioms" <<'PYTHON'
import re,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
for name in ('anchored_partition_sum', 'endpointPartitionEquiv', 'rooted_count_endpoint', 'root_grouped_formula', 'joint_grouped_formula', 'eligibleTypes_exact', 'cycles_type_multiplicity', 'wordTree_partition_formula', 'joint_partition_formula'):
    assert f"'KiwiLean.Wave53_1.{name}' depends on axioms:" in s, name
for row in re.findall(r"depends on axioms:\s*\[([^]]*)\]",s):
    assert set(map(str.strip,row.split(","))) <= {"propext","Classical.choice","Quot.sound"}, row
print("Wave 53.1: all headline axiom reports use only standard Lean axioms")
PYTHON
