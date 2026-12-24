#!/usr/bin/env bash
# Independent strict cold replay of all four ranked manuscript scopes.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
lake env bash -c '
set -euo pipefail
cold="$1"
old="$LEAN_PATH"
export LEAN_PATH="$cold"
IFS=: read -ra paths <<< "$old"
for path in "${paths[@]}"; do
  [[ "$path" == "$PWD/.lake/build/lib/lean" || "$path" == ".lake/build/lib/lean" ]] && continue
  export LEAN_PATH="$LEAN_PATH:$path"
done
sha256sum -c replays/s0006-source.sha256
while IFS= read -r f; do
  echo "CHECK $f"
  dest="$cold/${f%.lean}.olean"
  mkdir -p "$(dirname "$dest")"
  lean -j1 -DwarningAsError=true --error=hasSorry -o "$dest" "$f"
done < replays/s0006-modules.txt
' bash "$cold"
