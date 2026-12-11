#!/usr/bin/env bash
# Build the numeric certificates in bounded groups before checking the final theorem.
set -euo pipefail
cd "$(dirname "$0")/.."
for ((i=0; i<93; i+=4)); do
    targets=()
    for ((j=i; j<i+4 && j<93; j++)); do
        printf -v target 'KiwiLean.AuditC3FourTerm.Batch%03d' "$j"
        targets+=("$target")
    done
    lake build "${targets[@]}"
done
lake build KiwiLean.AuditC3KernelChecked
lake env lean -DwarningAsError=true KiwiLean/AuditC3KernelChecked.lean
