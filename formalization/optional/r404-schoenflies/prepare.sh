#!/usr/bin/env bash
# Populate only the ignored Lake source tree. Refuse to overwrite local edits.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../.."
mkdir -p .lake
dest=$PWD/.lake/schoenflies
rev=05a43d29cde026618777db3d4e4316204ccca237
check_port() (
  cd "$1"
  # The ambient adapter imports 128 modules. Use their post-patch hashes.
  awk -F '\t' '$1 ~ /^Schoenflies\./ {gsub(/[.]/,"/",$1); print $2 "  " $1 ".lean"; n++}
    END {if(n!=128) exit 1}' "$here/ambient-native-closure.tsv" | sha256sum --quiet -c -
  cmp LICENSE "$here/UPSTREAM-LICENSE"
)
if [[ -d "$dest" ]]; then
  check_port "$dest"
  exit 0
fi
stage=$(mktemp -d "$PWD/.lake/schoenflies.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
curl -fsSL --retry 3 "https://codeload.github.com/alonamaloh/schoenflies-lean/tar.gz/$rev" -o "$stage/src.tar.gz"
(
  cd "$stage"
  echo 'b88257d11decc0e82a7073d25c41eecf2f07c4796fe85cd1935f203d858d40d5  src.tar.gz' | sha256sum -c -
  mkdir port
  tar -xzf src.tar.gz --strip-components=1 -C port "schoenflies-lean-$rev/Schoenflies" "schoenflies-lean-$rev/LICENSE"
  cd port
  sha256sum --quiet -c "$here/upstream-source.sha256"
  patch -s --batch -p1 < "$here/lean435-port.patch"
)
check_port "$stage/port"
mv -T "$stage/port" "$dest"
