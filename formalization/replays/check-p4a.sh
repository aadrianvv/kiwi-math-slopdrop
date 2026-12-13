#!/usr/bin/env bash
# Replay the continuous level-one, moving-boundary and integer-observation
# power savings, including every local module in their joint import closure.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
lake build KiwiLean.P4a.OneSided KiwiLean.P4a.MovingSurvival
lake env lean --version | tee "$work/version"
grep -Eq 'version 4\.35\.0(,| |$)' "$work/version"
cat > "$work/endpoints.lean" <<'LEAN'
import KiwiLean.P4a.OneSided
import KiwiLean.P4a.MovingSurvival
#print axioms KiwiLean.P4b.exists_fbm
#print axioms KiwiLean.P4a.ordinary_density
#print axioms KiwiLean.P4a.paired_density
#print axioms KiwiLean.P4a.ordinary_killed
#print axioms KiwiLean.P4a.paired_killed
#print axioms KiwiLean.P4a.kernelOp_compact
#print axioms KiwiLean.P4a.kernelOp_dual
#print axioms KiwiLean.P4a.kernelOp_minorant
#print axioms KiwiLean.P4a.MarkovState.perron
#print axioms KiwiLean.P4a.MarkovState.power_saving
#print axioms KiwiLean.P4a.fbm_power_saving
#print axioms KiwiLean.P4a.same_survival
#print axioms KiwiLean.P4a.one_sided_survival
#print axioms KiwiLean.P4a.one_sided_continuum
#print axioms KiwiLean.P4a.moving_survival
#print axioms KiwiLean.P4a.integer_survival
LEAN
python3 - "$work" <<'PY'
import os, re, sys
from pathlib import Path
w=Path(sys.argv[1])
seen=set()
def visit(source):
    for name in re.findall(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(KiwiLean[\w.]+)",source.read_text(),re.M):
        if name not in seen:
            seen.add(name)
            visit(Path(name.replace(".", "/")+".lean"))
visit(w/"endpoints.lean")
files=[n.replace(".", "/")+".lean" for n in sorted(seen)]
if not files:
    sys.exit("Empty replay closure")
(w/"sources").write_bytes(b"\0".join(os.fsencode(f) for f in files)+b"\0")
PY
lake env xargs -0 -P "${REPLAY_JOBS:-1}" -n 1 bash -euo pipefail -c '
    lean -j1 -DwarningAsError=true -Dpp.fullNames=true "$1" | tee "$0/${1//\//.}.log"
' "$work" < "$work/sources"
lake env lean -j1 -DwarningAsError=true -Dpp.fullNames=true --stdin < "$work/endpoints.lean" | tee "$work/endpoints.log"
python3 - "$work" <<'PY'
import os, re, sys
from pathlib import Path
w=Path(sys.argv[1])
files=[Path(os.fsdecode(f)) for f in (w/"sources").read_bytes().split(b"\0") if f]
report=r"^'([^\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])"
allowed={"propext","Classical.choice","Quot.sound"}
reports=0
for f in files+[w/"endpoints.lean"]:
    names=re.findall(r"^\s*#print\s+axioms\s+(\S+)",f.read_text(),re.M)
    log=w/"endpoints.log" if f==w/"endpoints.lean" else w/(str(f).replace("/",".")+".log")
    got = re.findall(report, log.read_text(), re.M)
    if len(got) != len(names):
        sys.exit(f"{log}: expected {len(names)} axiom reports, got {len(got)}")
    for expected,(name,deps) in zip(names, got):
        if name != expected and not name.endswith("." + expected):
            sys.exit(f"{log}: expected {expected}, got {name}")
        unexpected = {x.strip() for x in deps.split(",") if x.strip()} - allowed
        if unexpected:
            sys.exit(f"{name}: unexpected axioms {sorted(unexpected)}")
        reports += 1
print(f"Verified {len(files)} modules and {reports} standard-only axiom reports")
PY
