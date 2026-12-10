#!/usr/bin/env bash
# Build the modular core, then strictly check every checked-in proof module.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
logs="$(mktemp -d)"
trap 'rm -rf "$logs"' EXIT

# This certificate enables warningAsError internally. Its expensive kernel
# replay runs once during the build rather than being repeated in the direct loop.
lake build KiwiLean.Wave51_7Full | tee -a "$logs/axioms"
mapfile -d '' -t files < <(find KiwiLean -type f -name '*.lean' -print0 | sort -z)
targets=(KiwiLean)
for file in "${files[@]}"; do
    target="${file%.lean}"
    targets+=("${target//\//.}")
done
lake build "${targets[@]}"
for file in "${files[@]}"; do
    [[ "$file" == KiwiLean/Wave51_7Certificate.lean ]] && continue
    printf '\nChecking %s\n' "$file"
    lake env lean -j1 -DwarningAsError=true "$file" | tee -a "$logs/axioms"
done
python3 - "$logs/axioms" <<'PY'
import re, sys
from pathlib import Path
out = Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
reports = re.findall(r"depends on axioms:\s*\[([^]]*)\]", out)
assert reports, "No axiom reports found"
for report in reports:
    deps = {x.strip() for x in report.split(",") if x.strip()}
    if not deps <= allowed:
        raise SystemExit(f"Unexpected dependencies: {sorted(deps - allowed)}")
print(f"{len(reports)} printed axiom reports use only the standard axioms")
PY
