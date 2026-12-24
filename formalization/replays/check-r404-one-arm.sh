#!/usr/bin/env bash
# Joint R404 statement using the optional rank-16 conformal chart provider.
# Prerequisites are the pinned toolchain and the Mathlib imports of R398.
set -euo pipefail
cd "$(dirname "$0")/.."
bash optional/r404-schoenflies/prepare.sh
export TAU_STAGE="${TAU_STAGE:-$PWD/.lake/kiwi-tau}"
mkdir -p "$TAU_STAGE"
export TAU_STAGE="$(cd "$TAU_STAGE" && pwd)"
if [[ ! -e "$TAU_STAGE/source-manifest.json" ]]; then
  rev=1f9b4414105d86e487a4ac4c3d3397076a44d0d2
  curl -fsSL --retry 3 "https://codeload.github.com/TauCetiProject/TauCeti/tar.gz/$rev" |
    python3 optional/r400/serial.py extract
fi
cmp optional/r400/source-manifest.json "$TAU_STAGE/source-manifest.json"
python3 - <<'PY'
import hashlib, json, os
from pathlib import Path
stage = Path(os.environ["TAU_STAGE"])
modules = json.loads((stage / "source-manifest.json").read_text())["modules"]
for name, record in modules.items():
    path = stage / (name.replace(".", "/") + ".lean")
    if hashlib.sha256(path.read_bytes()).hexdigest() != record["sha256"]:
        raise SystemExit(f"Unexpected provider source {path}")
PY
lake env bash -ec 'export LEAN_PATH="$TAU_STAGE:$LEAN_PATH"; python3 optional/r400/serial.py'
lake build KiwiLean.R398.KSMarkedCardy KiwiLean.R398.HalfRingCardy KiwiLean.R398.PeelTileChart \
  KiwiLean.R404.ShapeFromCriticalArms KiwiLean.R404.GateFromCriticalArms KiwiLean.R404.GatePositive KiwiLean.R404.FiveArea KiwiLean.R404.StaticAnchor \
  KiwiLean.R404.VariableArmWindow KiwiLean.R404.PivotalDiskOrder KiwiLean.R404.FillLimit KiwiLean.R404.MomentFixed \
  KiwiLean.R404.CutoffSnapshot KiwiLean.R404.AmplitudeAnnularTests
lake env bash -eu <<'REPLAY'
export LEAN_PATH="$TAU_STAGE:$LEAN_PATH"
modules=()
compile() {
  local root=$1 mod=$2 out=".lake/build/lib/lean/${2//./\/}.olean"
  lean --root="$root" -j1 -DwarningAsError=true --error=hasSorry -o "$out" "$root/${mod//./\/}.lean"
  modules+=("$mod")
}
compile optional/r398 KiwiLean.R398.TileDiskProvider
compile optional/r398 KiwiLean.R398.OneArmViaCardy
compile optional/r404-absolute-arm KiwiLean.R404.Dec24R398AbsoluteDisk
compile optional/r404-absolute-arm KiwiLean.R404.RankedFromCriticalArms
leanchecker --verbose "${modules[@]}"
REPLAY
