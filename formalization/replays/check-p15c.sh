#!/usr/bin/env bash
# Build the proof and replay each P15c module with warnings as errors.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.P15c
for file in KiwiLean/P15c/*.lean KiwiLean/P15c.lean; do
    lake env lean -j1 -DwarningAsError=true "$file" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
required = {
    "KiwiLean.P15c.exists_quality",
    "KiwiLean.P15c.net_joint",
    "KiwiLean.P15c.net_general",
    "KiwiLean.P15c.digital_net",
    "KiwiLean.P15c.digital_net_uniform",
    "KiwiLean.P15c.digital_sequence_bounded",
    "KiwiLean.P15c.digital_sequence_general",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, report in reports:
    extra = {x.strip() for x in report.split(",") if x.strip()} - allowed
    if extra:
        raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    required.discard(name)
if required:
    raise SystemExit(f"Missing axiom reports for {sorted(required)}")
print("P15c checked using only the standard axioms")
PY
