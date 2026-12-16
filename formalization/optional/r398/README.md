# R398: sharp one-arm and Euclidean diameter probabilities

[`KiwiLean.R398.sharpOneArm`](KiwiLean/R398/SharpOneArm.lean) proves the [one-arm theorem](../../../results/analysis-probability-and-optimization/r398-triangular-one-arm/PROOF.md) and its [diameter companion](../../../results/analysis-probability-and-optimization/r398-triangular-one-arm/DIAMETER.md) for independent fair sites of the unit triangular lattice. It takes no hypotheses. [The statement check](audit.lean) spells out the product law, lattice domains, boundary walks, and cluster diameter, then applies this theorem directly.

* The [boundary arm](../../KiwiLean/R398/ArmDomain.lean) starts at the **unconditioned** origin and ends at an inside site adjacent to the exterior. The result gives one positive microscopic constant and a power error, uniform over finite connected domains containing zero with no holes. The scale is the conformal radius at zero of the interior of the union of closed Voronoi tiles.
* The radius laws use Euclidean distance at least `r` and [graph distance](../../KiwiLean/R398/GraphArmDistance.lean) greater than `r`. Graph distance is proved to be the shortest nearest-neighbor path length. Its prefactor includes the [conformal factor of the unit graph ball](../../KiwiLean/R398/GraphArmPrefactor.lean).
* The [diameter](../../KiwiLean/R398/DiameterEvents.lean) is the Euclidean diameter of the set of white cluster centers, a singleton if the origin is black. Its tail above `r` has relative error of order `(log(log r)/log r)²`. For the cluster of the origin's own color the constant doubles. The white diameter constant is the limit of finite combinations of polygon conformal radii and the microscopic constant. Lean indexes directions by **pairs**: with `n` pairs the [paper grid](../../KiwiLean/R398/DiameterPaperGrid.lean) has `(2*n)^2` levels per coordinate.

[OneArmViaCardy.lean](KiwiLean/R398/OneArmViaCardy.lean) isolates a single crossing estimate. [KSMarkedCardy.lean](../../KiwiLean/R398/KSMarkedCardy.lean) proves it for the [two separated families of actual marked quadrilaterals](../../KiwiLean/R398/PeelScenePower.lean) used by the exploration. This does not claim the crossing estimate for all quadrilaterals, evaluate the lattice constants numerically, or address the pivotal example.

[TileDiskProvider.lean](KiwiLean/R398/TileDiskProvider.lean) proves that each domain in that test has the required conformal chart, including a continuous inverse on the closed domain. The lattice escape condition rules out bounded complementary components. At every point, a sufficiently small ball meets only tiles containing that point. On the frontier the incident contact sets share a common center. For interior approaches, two inside tiles sharing a vertex are adjacent; points of their shared edge approach that vertex from inside the region. This handles reentrant corners without any smoothness assumption. Normalization uses a rotation fixing zero.

## Optional dependency

The three optional modules here use the same [TauCeti revision](https://github.com/TauCetiProject/TauCeti/tree/1f9b4414105d86e487a4ac4c3d3397076a44d0d2) as [R400](../r400/README.md), copyright (c) 2026 The Tau Ceti contributors, under the [Apache License 2.0](https://github.com/TauCetiProject/TauCeti/blob/1f9b4414105d86e487a4ac4c3d3397076a44d0d2/LICENSE). The key results are pointed conformal mapping by the extremal family, the [continuous extension theorem](https://github.com/TauCetiProject/TauCeti/blob/1f9b4414105d86e487a4ac4c3d3397076a44d0d2/TauCeti/Analysis/Complex/Conformal/Caratheodory.lean#L206) and [boundary injectivity via connected approach](https://github.com/TauCetiProject/TauCeti/blob/1f9b4414105d86e487a4ac4c3d3397076a44d0d2/TauCeti/Analysis/Complex/Conformal/Inverse/BoundaryCluster.lean#L229). No donor sources are copied into this repository. The replay builds the same hash-checked 152-file provider cone as R400 (146 are in this adapter's import closure) with Kiwi's existing Lean 4.35.0 and Mathlib pins. The default library needs no additional dependency.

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

[The manifest](manifest.json) records the source hashes and topological order for the 528 Kiwi modules in this endpoint, including three optional ones. The replay checks every provider source and artifact's presence and all recorded source hashes before building the Kiwi modules into a new output directory. It ends with [the statement and axiom checks](audit.lean).
