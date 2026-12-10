#!/usr/bin/env bash
# Check the bundled resolution certificate in Lean's kernel, including the interval conclusion.
set -euo pipefail
project="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
bundle="${1:-$project/../results/number-theory-and-additive/wave-51-7-aragao-chapman-ortega-souza-interval-schur/checks}"
bundle="$(cd "$bundle" && pwd)"
export MATHLIB_CACHE_DIR="${MATHLIB_CACHE_DIR:-$project/.lake/mathlib-cache}"
cd "$project"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT

modules=(Wave51_7 Wave51_7Interval Wave51_7Normalization Wave51_7Resolution
    Wave51_7Basis Wave51_7ProofReplay Wave51_7Certificate Wave51_7Full)
sources=()
for module in "${modules[@]}"; do
    sources+=("KiwiLean/$module.lean")
done
mapfile -t imports < <(awk '/^(public )?(meta )?import Mathlib\./ {print $NF}' "${sources[@]}" | sort -u)
lake exe cache get "${imports[@]}"
export WAVE51_7_BUNDLE_DIR="$bundle"
# Build the certificate once. The heavier elaboration invokes Python internally.
lake build +KiwiLean.Wave51_7Full 2>&1 | tee "$tmp/axioms"

for source in "${sources[@]}"; do
    if [[ "$source" != KiwiLean/Wave51_7Certificate.lean ]]; then
        lake env lean -j1 -DwarningAsError=true "$source" | tee -a "$tmp/axioms"
    fi
done
python3 - "$tmp/axioms" <<'PY'
from pathlib import Path
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = {
    "quarterTraceProof", "quarter_grid_obstruction", "four_colour_interval_iff",
    "four_colour_interval_threshold", "four_colour_strict_gap", "interval_discrete_conjecture_false",
}
data = Path(sys.argv[1]).read_text(encoding="utf-8")
seen = set()
for name, report in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", data):
    deps = {part.strip() for part in report.split(",") if part.strip()}
    if not deps <= allowed:
        raise SystemExit(f"{name}: unexpected axioms {sorted(deps - allowed)}")
    seen.add(name.rsplit(".", 1)[-1])
for name in re.findall(r"'([^']+)' does not depend on any axioms", data):
    seen.add(name.rsplit(".", 1)[-1])
if not expected <= seen:
    raise SystemExit(f"Missing axiom reports: {sorted(expected - seen)}")
print("Wave 51.7 certificate and interval theorems use only standard axioms.")
PY
