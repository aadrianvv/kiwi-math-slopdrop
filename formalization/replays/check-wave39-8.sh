#!/usr/bin/env bash
# Check the polarity witness and the degree-eight cut proof of the extremal number.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.Wave39_8Exact
for file in KiwiLean/Wave39_8*.lean; do
    lake env lean -j1 -DwarningAsError=true "$file" | tee -a "$log"
done
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
required = {
    "KiwiLean.Wave39_8.ex_70_C4",
    "KiwiLean.Wave39_8.no_surviving_profile",
    "KiwiLean.Wave39_8.cut_eight_impossible",
    "KiwiLean.Wave39_8.witnessGraph_uniqueCommon",
    "KiwiLean.Wave39_8.witnessGraph_card_edges",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, report in reports:
    extra = {x.strip() for x in report.split(",") if x.strip()} - allowed
    if extra:
        raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    required.discard(name)
if required:
    raise SystemExit(f"Missing axiom reports for {sorted(required)}")
print(f"{len(reports)} Wave 39.8 axiom reports passed")
PY
