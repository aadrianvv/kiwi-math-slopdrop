#!/usr/bin/env bash
# Full replay for Sah–Sawhney Question 24 (Wave 45.5).
set -euo pipefail

here="$(cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT

cxx="${CXX:-g++}"
formal="$here/../../../../formalization/replay"
python3 - "$here/planar-triangulations-n5-n12.g6" <<'PY'
import hashlib
import pathlib
import sys
path = pathlib.Path(sys.argv[1])
digest = hashlib.sha256(path.read_bytes()).hexdigest()
expected = "025f4d5a1cd04f640e626ea33e5cf955e7f7d4882d19437bc2ca8472cc9a4471"
if digest != expected:
    raise SystemExit(f"{path.name}: expected SHA-256 {expected}, got {digest}")
print(f"{path.name}: SHA-256 verified")
PY

"$cxx" -O3 -UNDEBUG -std=c++17 "$here/check-planar-specialty-10-29.cpp" -o "$tmp/check"
"$cxx" -O3 -UNDEBUG -std=c++17 "$here/generate-small-triangulations.cpp" -o "$tmp/generate"

"$tmp/check" < "$here/planar-triangulations-n5-n12.g6" | tee "$tmp/catalogue.out"
"$tmp/generate" > "$tmp/generated.g6"
python3 "$formal/wave45_5_catalogue_iso.py" "$here/planar-triangulations-n5-n12.g6" "$tmp/generated.g6"
"$tmp/check" < "$tmp/generated.g6" > "$tmp/generated.out"
cmp "$tmp/catalogue.out" "$tmp/generated.out"
printf '%s\n' 'Bundled and independently generated catalogue results agree for 10–29.'
"$cxx" -O2 -Wall -Wextra -Werror -std=c++17 "$formal/wave45_5_profiles.cpp" -o "$tmp/profiles"
"$tmp/profiles"
"$cxx" -O3 -UNDEBUG -Wall -Wextra -Werror -std=c++17 "$formal/wave45_5_catalogue_mask.cpp" -o "$tmp/masks"
"$tmp/masks" "$here/planar-triangulations-n5-n12.g6"
python3 "$here/replay-planar-specialty-31-32.py"
printf '%s\n' 'Wave 45.5 replay passed.'
