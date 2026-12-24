set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake build Mathlib.Data.Matrix.Basic Mathlib.Topology.Algebra.InfiniteSum.Real \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Topology.Algebra.InfiniteSum.NatInt \
  Mathlib.Analysis.SpecificLimits.Basic
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
old=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$cold"
IFS=: read -ra paths <<< "$old"
for path in "${paths[@]}"; do
  [[ "$path" == "$PWD/.lake/build/lib/lean" || "$path" == ".lake/build/lib/lean" ]] && continue
  export LEAN_PATH="$LEAN_PATH:$path"
done
sha256sum -c replays/s0270-source.sha256
mkdir -p "$cold/KiwiLean/S0270"
for module in Trace Recurrence Refinement Summability; do
  lean -j1 -DwarningAsError=true --error=hasSorry \
    -o "$cold/KiwiLean/S0270/$module.olean" "KiwiLean/S0270/$module.lean"
done
lean -j1 -DwarningAsError=true --error=hasSorry checks/S0270Audit.lean
