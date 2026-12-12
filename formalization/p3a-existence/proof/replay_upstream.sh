#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
base="$(realpath ../lean-smoke-v4.35.0)"
export PATH="$base/lean-4.35.0-linux/bin:$PATH"
export LEAN_PATH="$PWD:$base/mathlib/.lake/build/lib/lean"
LEAN_PATH="$LEAN_PATH:$(realpath ../p3a-subspace-replay/compiled)"
for dir in "$base/mathlib"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$dir"; done
lean -j1 -DwarningAsError=true -R . "$@"
