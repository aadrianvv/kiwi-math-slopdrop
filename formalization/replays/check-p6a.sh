#!/usr/bin/env bash
# Build the proof and replay each P6a module with warnings as errors.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build KiwiLean.P6a
printf '%s\0' KiwiLean/P6a/*.lean KiwiLean/P6a.lean |
    lake env xargs -0 -P "${REPLAY_JOBS:-1}" -n 1 lean -j1 -DwarningAsError=true | tee -a "$log"
python3 - "$log" <<'PY'
import re
import sys
from pathlib import Path

reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", Path(sys.argv[1]).read_text())
required = {
    "KiwiLean.P6a.Scalar.Profile.positive_masses",
    "KiwiLean.P6a.Scalar.Profile.entropy_unique",
    "KiwiLean.P6a.mem_stablePolytope",
    "KiwiLean.P6a.mem_stablePolytope_compGraph",
    "KiwiLean.P6a.stableInner_limit",
    "KiwiLean.P6a.stable_volume_extensions",
    "KiwiLean.P6a.stable_volume_product",
    "KiwiLean.P6a.stable_graph_rates",
    "KiwiLean.P6a.graph_polytope_stability",
    "KiwiLean.P6a.poset_stability",
    "KiwiLean.P6a.upper_rate",
    "KiwiLean.P6a.lower_rate",
    "KiwiLean.P6a.extremal_rates",
    "KiwiLean.P6a.Scalar.Profile.entropy",
    "KiwiLean.P6a.Scalar.Profile.attained",
    "KiwiLean.P6a.sum_log_le",
    "KiwiLean.P6a.grid_mahler",
    "KiwiLean.P6a.grid_upper",
    "KiwiLean.P6a.grid_orders",
    "KiwiLean.P6a.orders_limit",
    "KiwiLean.P6a.gridInner_limit",
    "KiwiLean.P6a.volume_extensions",
    "KiwiLean.P6a.volume_product",
    "KiwiLean.P6a.graph_rates",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, report in reports:
    extra = {x.strip() for x in report.split(",") if x.strip()} - allowed
    if extra:
        raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    required.discard(name)
if required:
    raise SystemExit(f"Missing axiom reports for {sorted(required)}")
print("P6a checked using only the standard axioms")
PY
