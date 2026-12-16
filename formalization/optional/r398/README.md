# R398: the chart and half-ring inputs discharged

[OneArmViaCardy.lean](KiwiLean/R398/OneArmViaCardy.lean) reduces the absolute critical one-arm and literal Euclidean diameter asymptotics to one remaining hypothesis, [the quantitative crossing estimate on marked quadrilaterals](../../KiwiLean/R398/PeelScenePower.lean). This is **not** an unconditional proof of the asymptotics. The crossing test is for actual finite lattice domains, in the two separated families used by the argument.

[TileDiskProvider.lean](KiwiLean/R398/TileDiskProvider.lean) proves that each domain in that test has the required conformal chart, including a continuous inverse on the closed domain. The lattice escape condition rules out bounded complementary components. At every point, a sufficiently small ball meets only tiles containing that point. On the frontier the incident contact sets share a common center. For interior approaches, two inside tiles sharing a vertex are adjacent; points of their shared edge approach that vertex from inside the region. This handles reentrant corners without any smoothness assumption. Normalization uses a rotation fixing zero.

## Optional dependency

The two adapter modules here use the same [TauCeti revision](https://github.com/TauCetiProject/TauCeti/tree/1f9b4414105d86e487a4ac4c3d3397076a44d0d2) as [R400](../r400/README.md), copyright (c) 2026 The Tau Ceti contributors, under the [Apache License 2.0](https://github.com/TauCetiProject/TauCeti/blob/1f9b4414105d86e487a4ac4c3d3397076a44d0d2/LICENSE). The key results are pointed conformal mapping by the extremal family, the [continuous extension theorem](https://github.com/TauCetiProject/TauCeti/blob/1f9b4414105d86e487a4ac4c3d3397076a44d0d2/TauCeti/Analysis/Complex/Conformal/Caratheodory.lean#L206) and [boundary injectivity via connected approach](https://github.com/TauCetiProject/TauCeti/blob/1f9b4414105d86e487a4ac4c3d3397076a44d0d2/TauCeti/Analysis/Complex/Conformal/Inverse/BoundaryCluster.lean#L229). No donor sources are copied into this repository. The replay builds the same hash-checked 152-file provider cone as R400 (146 are in this adapter's import closure) with Kiwi's existing Lean 4.35.0 and Mathlib pins. The default library needs no additional dependency.

## Reproduction

From a fresh Kiwi checkout with the pinned toolchain and Mathlib artifacts available:

```bash
set -euo pipefail
export TAU_STAGE="$(mktemp -d)"
rev=1f9b4414105d86e487a4ac4c3d3397076a44d0d2
cd formalization
curl -fsSL "https://codeload.github.com/TauCetiProject/TauCeti/tar.gz/$rev" |
  python3 optional/r400/serial.py extract
cmp optional/r400/source-manifest.json "$TAU_STAGE/source-manifest.json"
lake env bash -c 'export LEAN_PATH="$TAU_STAGE:$LEAN_PATH"; python3 optional/r400/serial.py'
lake env python3 optional/r398/check-kiwi.py
```

[The manifest](manifest.json) records the source hashes and topological order for the 391 Kiwi modules in this endpoint, including both optional ones. The replay checks every provider source and artifact's presence and all recorded source hashes before building the Kiwi modules into a new output directory. It ends with [the statement and axiom checks](audit.lean).
