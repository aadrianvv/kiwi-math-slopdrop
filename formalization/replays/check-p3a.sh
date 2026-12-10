#!/usr/bin/env bash
# Replay the constructive classification, prescribed constants and legacy finite cases.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.P3aConstants KiwiLean.P3aCoverPeriod
for file in KiwiLean/P3a*.lean; do
    lake env lean -j1 -DwarningAsError=true "$file" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
required = {
    "KiwiLean.P3a.positive_weights_sufficiency",
    "KiwiLean.P3a.prescribed_constant_sufficiency",
    "KiwiLean.P3a.finiteExcessCover_iff_tilesFiniteCyclic",
    "KiwiLean.P3a.repCount_plainCover_iff",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, report in reports:
    extra = {x.strip() for x in report.split(",") if x.strip()} - allowed
    if extra:
        raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    required.discard(name)
if required:
    raise SystemExit(f"Missing axiom reports for {sorted(required)}")
print(f"{len(reports)} P3a axiom reports passed")
PY
