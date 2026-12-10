#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT
mkdir -p "$build_dir/KiwiLean/Nill"
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$1:${LEAN_PATH:-}"
  while IFS= read -r module; do
    lean -j1 -DwarningAsError=true --root=. \
      -o "$1/KiwiLean/Nill/$module.olean" "KiwiLean/Nill/$module.lean"
  done < replays/wave1-1-modules.txt
' bash "$build_dir"
