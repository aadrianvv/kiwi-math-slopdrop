# P26b · Recovery from middle stresses

## Checked generic theorem

[Generic](KiwiLean/R420/Generic.lean) proves both conclusions of
[the generic companion](../projects/rigidity-and-middle-stresses/STRESSES.md).
For every s ≥ 2, take a mod-two homology sphere of dimension 2s−1,
including its link conditions. Every minimal nonface must have at most
s+1 vertices. The coordinates in ℝ^(2s) are algebraically independent
over ℚ.

* `generic_recovery` says the affine dependencies are exactly the real
  linear span of all derivatives of order s−1 of the affine s-stresses.
* `generic_reconstruction` compares two configurations on the same
  label set. Their complexes may differ. If their affine s-stress spaces
  coincide, an invertible affine map carries each labeled point to its
  counterpart.

[Stress](KiwiLean/R420/Stress.lean) identifies stresses with homogeneous
polynomials subject to face support and the directional derivative
equations for the coordinate rows and the sum row.
[Derivatives](KiwiLean/R420/Derivatives.lean) uses the factorial pairing
to reduce derivative generation to detecting nonzero linear classes by
multiplication in the quotient ring.

## Proof

1. [EvenCartier](KiwiLean/R420/EvenCartier.lean) pairs off all the
   parameter rows in characteristic two. [Anisotropy](KiwiLean/R420/Anisotropy.lean)
   uses an integral lift and comparison of ranks to show that no nonzero
   middle class in the generic rational quotient has square zero.
2. [Exchange](KiwiLean/R420/Exchange.lean) varies the parameters and
   applies a [double commutator identity](KiwiLean/R420/DoubleCommutator.lean)
   to a semisimple endomorphism F. The resulting identity F(a)b = aF(b)
   holds directly in the quotient.
3. [Descent](KiwiLean/R420/Descent.lean) applies
   [prolongation](KiwiLean/R420/Prolong.lean) repeatedly until the
   operator is scalar. [Detection](KiwiLean/R420/Detection.lean) then
   proves detection after adjoining the sum of the variables.
4. [Transfer](KiwiLean/R420/Transfer.lean) embeds the parameter field
   into the reals and uses [coefficient functionals](KiwiLean/R420/ScalarTransfer.lean)
   to preserve detection under extension of scalars.
   [Reconstruction](KiwiLean/R420/Reconstruction.lean) passes from
   equal dependency spaces to a labeled affine equivalence.

## Remaining scope

The [natural-coordinate theorem](../projects/rigidity-and-middle-stresses/AFFINE.md)
requires reconstruction for convex simplicial polytopes in their given
coordinates, with no algebraic independence hypothesis. That part remains
open in Lean. In particular, the generic theorem does not specialize to
a fixed nongeneric configuration by continuity. The ranked row is partial.

## Natural coordinates

[Closure](KiwiLean/R420/Closure.lean) proves the multiplication law (9)
of §2. The hypotheses on the finite-dimensional reduction are socle
duality, the missing-face bound, injectivity of ℓ² in degree s−1 and
injectivity of ℓ on each vertex image in degree s. Under these hypotheses
the invisible forms carry a commutative associative product with unit ℓ,
satisfying xy = ℓ(x ∗ y).

[FaceSum](KiwiLean/R420/FaceSum.lean) and
[Symmetry](KiwiLean/R420/Symmetry.lean) give an identity summed over
omitted factors. [Balance](KiwiLean/R420/Balance.lean) inserts repeated
copies of a single factor and cancels the summands by induction.
[Divide](KiwiLean/R420/Divide.lean) then descends to degree zero.

[Lift](KiwiLean/R420/Lift.lean) proves uniqueness of a quadratic
correction by moving the origin. [Crease](KiwiLean/R420/Crease.lean)
deduces a separating hyperplane from a nontrivial
[lift](KiwiLean/R420/Lifted.lean) with the
[graph hypotheses](KiwiLean/R420/PolyGraph.lean). The geometric
hypotheses, the construction of the lift from the products, and the
exclusion of a separating hyperplane remain to be verified.

[Representatives](KiwiLean/R420/Representatives.lean) gives one bilinear
choice of representatives for all products of extra rows.
[MixedProduct](KiwiLean/R420/MixedProduct.lean) polarizes associativity
from a neighborhood of one origin. [RowLift](KiwiLean/R420/RowLift.lean)
combines the mixed identities and the edge equations to get a separating
height. [Boundary](KiwiLean/R420/Boundary.lean) verifies the graph
hypotheses using exposed faces. [OddGap](KiwiLean/R420/OddGap.lean)
proves that all linear forms cannot be invisible in the odd section
under the stated duality, interpolation, injectivity and missing-face
hypotheses.

## Replay

From the repository root with the pinned toolchain, run

```bash
bash formalization/replays/check-top50-progress.sh R420
```

The generic theorems use only `propext`, `Classical.choice` and `Quot.sound`.
