#!/usr/bin/env bash
# Replay the sharp connected-palette packing theorem in Lean.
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
  done < replays/audit-a4-modules.txt
' bash "$build_dir" | tee "$build_dir/axioms"
python3 - "$build_dir/axioms" <<'PYTHON'
import re,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
for name in ("finite_square_comparison","planar_density_lower","connected_palette_sharp_density"):
    assert f"'KiwiLean.AuditA4.{name}' depends on axioms:" in s, name
for row in re.findall(r"depends on axioms:\s*\[([^]]*)\]",s):
    assert set(map(str.strip,row.split(","))) <= {"propext","Classical.choice","Quot.sound"}, row
print("Audit A4: all headline axiom reports use only standard Lean axioms")
PYTHON
