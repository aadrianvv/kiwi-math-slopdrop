#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
root="$PWD"
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
lake env bash -c '
set -euo pipefail
root="$1"; cold="$2"
old="${LEAN_PATH:-}"
export LEAN_PATH="$cold"
IFS=: read -ra paths <<< "$old"
for path in "${paths[@]}"; do
  [[ "$path" = /* ]] || path="$root/$path"
  [[ "$path" == "$root/.lake/build/lib/lean" ]] && continue
  export LEAN_PATH="$LEAN_PATH:$path"
done
cd "$root"
sha256sum -c replays/s0002-source.sha256
while IFS="	" read -r module rel; do
  echo "CHECK $module"
  dest="$cold/${module//.//}.olean"
  mkdir -p "$(dirname "$dest")"
  lean -j1 -DwarningAsError=true --error=hasSorry -o "$dest" "$rel"
done < "$root/replays/s0002-modules.tsv"
lean -j1 -DwarningAsError=true --error=hasSorry "$root/replays/S0002KernelEndpointAudit.lean"
' bash "$root" "$cold"
