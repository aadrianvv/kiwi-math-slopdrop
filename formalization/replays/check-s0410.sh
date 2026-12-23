set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
old=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$cold"
IFS=: read -ra paths <<< "$old"
for path in "${paths[@]}"; do
  [[ "$path" == "$PWD/.lake/build/lib/lean" || "$path" == ".lake/build/lib/lean" ]] && continue
  export LEAN_PATH="$LEAN_PATH:$path"
done
export cold
check_module() {
  local f="$1"
  local dest="$cold/${f%.lean}.olean"
  mkdir -p "$(dirname "$dest")"
  echo "CHECK $f"
  lean -j1 -DwarningAsError=true --error=hasSorry -o "$dest" "$f"
}
export -f check_module
sha256sum -c replays/s0410-source.sha256
for f in \
  KiwiLean/S0410/Basic.lean \
  KiwiLean/S0410/Endpoints.lean \
  KiwiLean/S0410/Masks.lean \
  KiwiLean/S0410/Normalize.lean \
  KiwiLean/S0410/Order.lean \
  KiwiLean/S0410/CensusDef.lean \
  KiwiLean/S0410/CensusChunks.lean \
  KiwiLean/S0410/CensusSpec.lean \
  KiwiLean/S0410/Midpoint.lean \
  KiwiLean/S0410/Interval.lean \
  KiwiLean/S0410/PolynomialBasis.lean \
  KiwiLean/S0410/VectorApolar.lean \
  KiwiLean/S0410/VectorAlgebra.lean \
  KiwiLean/S0410/Level.lean \
  KiwiLean/S0410/VectorMatrix.lean \
  KiwiLean/S0410/ExponentEnum.lean \
  KiwiLean/S0410/RankCommon.lean \
  KiwiLean/S0410/Ranks/Rank0.lean \
  KiwiLean/S0410/Ranks/Rank1.lean \
  KiwiLean/S0410/Ranks/Rank2.lean \
  KiwiLean/S0410/Ranks/Rank3.lean \
  KiwiLean/S0410/Ranks/Rank4.lean \
  KiwiLean/S0410/Ranks/Rank5.lean \
  KiwiLean/S0410/Ranks/Rank6.lean \
  KiwiLean/S0410/Ranks/Rank7.lean \
  KiwiLean/S0410/Ranks/Rank8.lean \
  KiwiLean/S0410/Ranks/Rank9.lean \
  KiwiLean/S0410/Hilbert.lean; do
  check_module "$f"
done
find KiwiLean/S0410/Census -name 'Chunk*.lean' -print0 | sort -z | \
  xargs -0 -P"${S0410_JOBS:-2}" -n1 bash -c 'check_module "$1"' _
for f in \
  KiwiLean/S0410/Census/All.lean \
  KiwiLean/S0410/Census/Certified.lean \
  KiwiLean/S0410/Census.lean; do
  check_module "$f"
done
lean -j1 -DwarningAsError=true --error=hasSorry checks/S0410Audit.lean
