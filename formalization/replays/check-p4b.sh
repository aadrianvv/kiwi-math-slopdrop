#!/usr/bin/env bash
# Replay the complete integrated fractional Brownian persistence theorem.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
lake build KiwiLean.P4b.FullIntegratedPersistence KiwiLean.P4b.FBMCanonical
lake env lean --version | tee "$work/version"
grep -Eq 'version 4\.35\.0(,| |$)' "$work/version"
python3 - "$work" <<'PY'
import os, re, sys
from pathlib import Path
w=Path(sys.argv[1])
seen=set()
def visit(name):
    if name in seen:
        return
    seen.add(name)
    p=Path(name.replace(".", "/")+".lean")
    for d in re.findall(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(KiwiLean[\w.]+)",p.read_text(),re.M):
        visit(d)
visit("KiwiLean.P4b.FullIntegratedPersistence")
visit("KiwiLean.P4b.FBMCanonical")
files=[n.replace(".", "/")+".lean" for n in sorted(seen)]
if len({Path(f).name for f in files})!=len(files):
    sys.exit("Duplicate Lean source basenames in replay closure")
(w/"sources").write_bytes(b"\0".join(os.fsencode(f) for f in files)+b"\0")
PY
lake env xargs -0 -P "${REPLAY_JOBS:-1}" -n 1 bash -euo pipefail -c '
    lean -j1 -DwarningAsError=true -Dpp.fullNames=true "$1" | tee "$0/${1##*/}.log"
' "$work" < "$work/sources"
lake env lean -j1 -DwarningAsError=true -Dpp.fullNames=true --stdin <<'LEAN' | tee "$work/endpoints.log"
import KiwiLean.P4b.FullIntegratedPersistence
import KiwiLean.P4b.FBMCanonical
#print axioms KiwiLean.P4b.exists_fbm
#print axioms KiwiLean.P4b.exists_lamperti
#print axioms KiwiLean.P4b.LampertiLaw.exists_rate
#print axioms KiwiLean.P4b.StationaryRates.unique
#print axioms KiwiLean.P4b.StationaryRates.principle
#print axioms KiwiLean.P4b.canonical_stationary_rates
#print axioms KiwiLean.P4b.stationary_bounds
#print axioms KiwiLean.P4b.StationaryRates.quarter
#print axioms KiwiLean.P4b.full_integrated_persistence
LEAN
python3 - "$work" <<'PY'
import os, re, sys
from pathlib import Path
w=Path(sys.argv[1])
files=[Path(os.fsdecode(f)) for f in (w/"sources").read_bytes().split(b"\0") if f]
report=r"^'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])"
allowed={"propext","Classical.choice","Quot.sound"}
reports=0
for f in files+[None]:
    if f:
        names=re.findall(r"^\s*#print\s+axioms\s+(\S+)",f.read_text(),re.M)
        log=w/(f.name+".log")
    else:
        names=["KiwiLean.P4b."+n for n in (
            "exists_fbm", "exists_lamperti", "LampertiLaw.exists_rate",
            "StationaryRates.unique", "StationaryRates.principle",
            "canonical_stationary_rates", "stationary_bounds",
            "StationaryRates.quarter", "full_integrated_persistence")]
        log=w/"endpoints.log"
    for name,deps in re.findall(report,log.read_text(),re.M):
        if unexpected:={x.strip() for x in deps.split(",") if x.strip()}-allowed:
            sys.exit(f"{name}: unexpected axioms {sorted(unexpected)}")
        matched=[x for x in names if name==x or name.endswith("."+x)]
        if matched:
            names.remove(max(matched,key=len))
        reports+=1
    if names:
        sys.exit(f"{log}: missing reports for {names}")
print(f"Verified {len(files)} modules and {reports} standard-only axiom reports")
PY
