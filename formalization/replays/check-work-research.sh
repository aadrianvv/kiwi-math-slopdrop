#!/usr/bin/env bash
# Focused replay for the top-50 work after the Dot integration.
set -euo pipefail
cd "$(dirname "$0")/.."
modules=(
  KiwiLean.R404.NarrowAspectRSW
  KiwiLean.R007.ConditionedSideProfile
  KiwiLean.R007.ExactSizeSideLaw
  KiwiLean.R007.UniformDurfeeLimit
  KiwiLean.R007.MovingCapIntegrals
  KiwiLean.R007.NormalizerFormula
  KiwiLean.R033.DyadicEndpointTransfer
  KiwiLean.S0047.DirectBand
  KiwiLean.P26a.ProjectedScalar
  KiwiLean.R411.LowOrderSpline
  KiwiLean.R411.SplineEnvelope
  KiwiLean.R411.HalfLineKernel
)
lake build "${modules[@]}"
lake env bash -euc '
  for mod in "$@"; do
    lean -j1 -DwarningAsError=true --error=hasSorry "${mod//./\/}.lean"
  done
  leanchecker --verbose "$@"
' replay "${modules[@]}"
