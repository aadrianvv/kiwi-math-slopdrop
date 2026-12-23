set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake build KiwiLean.R200.Draw
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
old=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$cold"
IFS=: read -ra paths <<< "$old"
for path in "${paths[@]}"; do
  [[ "$path" == "$PWD/.lake/build/lib/lean" || "$path" == ".lake/build/lib/lean" ]] && continue
  export LEAN_PATH="$LEAN_PATH:$path"
done
sha256sum -c replays/r200-source.sha256
mkdir -p "$cold/KiwiLean/R209" "$cold/KiwiLean/R200"
compile() {
  local module="$1"
  lean -j1 -DwarningAsError=true --error=hasSorry \
    -o "$cold/${module//.//}.olean" "${module//.//}.lean"
}
compile KiwiLean.R209.CommonOrder
compile KiwiLean.R209.FiniteFieldOrders
compile KiwiLean.R209.OrderProducts
compile KiwiLean.R209.TemplateBlocks
compile KiwiLean.R209.TemplateTable
compile KiwiLean.R209.SmallOrderCounting
compile KiwiLean.R209.SmallOrderNumerics
compile KiwiLean.R200.Uniform
compile KiwiLean.R200.OrderMean
compile KiwiLean.R200.FieldMean
compile KiwiLean.R200.Draw
lean -j1 -DwarningAsError=true --error=hasSorry checks/R200Audit.lean
