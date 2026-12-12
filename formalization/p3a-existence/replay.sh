#!/usr/bin/env bash
# Usage: bash replay.sh /path/to/lean-4.35.0/bin/lean /path/to/pinned/mathlib
set -euo pipefail
lean="$(realpath "${1:?supply the Lean executable}")"
mathlib="$(realpath "${2:?supply the mathlib checkout}")"
cd "$(dirname "$0")"
mathrev=56a005855ea17e0b0958f73ec801ae140b0a1679
uprev=e345643c2531c6902c38d316c3490f5b55b182cc
"$lean" --version | grep -q 'version 4\.35\.0\b'
test "$(git -C "$mathlib" rev-parse HEAD)" = "$mathrev"
test -d "$mathlib/.lake/build/lib/lean/Mathlib" || {
  echo "Populate the pinned mathlib build cache before running this script." >&2; exit 1;
}
mkdir -p lean-smoke-v4.35.0
test -e lean-smoke-v4.35.0/mathlib || ln -s "$mathlib" lean-smoke-v4.35.0/mathlib
test -e lean-smoke-v4.35.0/lean-4.35.0-linux || ln -s "$("$lean" --print-prefix)" lean-smoke-v4.35.0/lean-4.35.0-linux
test "$(realpath lean-smoke-v4.35.0/mathlib)" = "$mathlib"
test "$(realpath lean-smoke-v4.35.0/lean-4.35.0-linux/bin/lean)" = "$lean"
if [ ! -e p3a-subspace-replay/replay_dependency.py ]; then
  mkdir -p p3a-subspace-replay
  temp="$(mktemp -d)"
  trap 'rm -rf "$temp"' EXIT
  git clone --quiet https://github.com/rwst/Subspace-Theorems.git "$temp/upstream"
  git -C "$temp/upstream" archive "$uprev" | tar -x -C p3a-subspace-replay
  cp upstream-patches/replay_dependency.py p3a-subspace-replay/
fi
# Apply from the archive root explicitly. Git apply launched in that nested
# directory can silently skip these paths relative to the enclosing Kiwi checkout.
compat_patch="$PWD/upstream-patches/lean-4.35.0.patch"
if ! patch --dry-run --reverse --force --fuzz=0 -p1 -d p3a-subspace-replay -i "$compat_patch" >/dev/null 2>&1; then
  patch --forward --batch --fuzz=0 -p1 -d p3a-subspace-replay -i "$compat_patch"
fi
python3 p3a-subspace-replay/replay_dependency.py
test -f p3a-subspace-replay/compiled/DiophantineApproximation/UnitEquationSeveral.olean
mkdir -p proof/KiwiLean
for module in P3aConstructive P3aConstantFactors P3aCoverPeriod P3aCyclicCover P3aDigitTiling P3aExcess P3aFiber P3aPlainCover P3aRepresentations; do
  cp "../KiwiLean/$module.lean" "proof/KiwiLean/$module.lean"
done
cd proof
python3 replay_public_p3a.py
bash replay_upstream.sh -o KiwiLean/P3aCoverPeriod.olean KiwiLean/P3aCoverPeriod.lean
bash replay_upstream.sh -o KiwiLean/P3aConstantFactors.olean KiwiLean/P3aConstantFactors.lean
python3 replay_closure.py SingleMassDirection P3aSingleWeight
bash replay_upstream.sh SingleMassDirection.lean
bash replay_upstream.sh P3aSingleWeight.lean

if [ "${3:-}" = --supplement ]; then
  for module in P3aConstantConstruction P3aConstants P3aMixedAssembly P3aMixedCount P3aMixedNumerals P3aMixedPacking P3aMultipliers P3aOnsetFinite P3aPacking P3aRadix; do
    cp "../../KiwiLean/$module.lean" "KiwiLean/$module.lean"
  done
  python3 replay_public_p3a.py KiwiLean.P3aConstants
  python3 replay_public_p3a.py KiwiLean.P3aOnsetFinite
  python3 replay_closure.py ExactP3aMahlerRatio ExactP3aFiniteKernel MahlerFiniteBooleanTest P3aRadialTorsionJoint WeightedCoverSupport CoverExcessAccounting BasePrimeExcess P3aActualBasePrimes MahlerStateRootOrders P3aActualIntegralMultipliers MahlerIteratedRootFixing MahlerIntegralProduct P3aMahlerWeightedPolynomial P3aFullConstants CoverExcessFoldDecision P3aOnsetCandidateNumerators P3aOnsetShift P3aMahlerEffectivePrefix P3aOnsetUniqueness P3aOnsetCertificateSufficiency P3aOnsetReconstruct P3aLeastPositiveOnset P3aOnsetCandidateValidity P3aPositiveOnsetList P3aDyadicOptima P3aAutomaticBase
  bash replay_upstream.sh ExactP3aMahlerRatio.lean
  bash replay_upstream.sh ExactP3aFiniteKernel.lean
  bash replay_upstream.sh MahlerFiniteBooleanTest.lean
  bash replay_upstream.sh P3aRadialTorsionJoint.lean
  bash replay_upstream.sh WeightedCoverSupport.lean
  bash replay_upstream.sh CoverExcessAccounting.lean
  bash replay_upstream.sh BasePrimeExcess.lean
  bash replay_upstream.sh P3aActualBasePrimes.lean
  bash replay_upstream.sh MahlerStateRootOrders.lean
  bash replay_upstream.sh P3aActualIntegralMultipliers.lean
  bash replay_upstream.sh MahlerIteratedRootFixing.lean
  bash replay_upstream.sh MahlerIntegralProduct.lean
  bash replay_upstream.sh P3aMahlerWeightedPolynomial.lean
  bash replay_upstream.sh P3aFullConstants.lean
  bash replay_upstream.sh CoverMemoryDecode.lean
  bash replay_upstream.sh CoverExcessLeastResidues.lean
  bash replay_upstream.sh CoverExcessFoldDecision.lean
  bash replay_upstream.sh P3aOnsetCandidateNumerators.lean
  bash replay_upstream.sh P3aOnsetShift.lean
  bash replay_upstream.sh P3aMahlerEffectivePrefix.lean
  bash replay_upstream.sh P3aOnsetUniqueness.lean
  bash replay_upstream.sh P3aOnsetCertificateSufficiency.lean
  bash replay_upstream.sh P3aOnsetReconstruct.lean
  bash replay_upstream.sh P3aOnsetDecision.lean
  bash replay_upstream.sh P3aLeastOnsetDecision.lean
  bash replay_upstream.sh P3aLeastPositiveOnset.lean
  bash replay_upstream.sh P3aPositiveOnsetList.lean
  bash replay_upstream.sh P3aDyadicOptima.lean
  bash replay_upstream.sh P3aAutomaticBase.lean
fi
