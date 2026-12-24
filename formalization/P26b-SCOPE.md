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

[OddSign](KiwiLean/R420/OddSign.lean) reduces both recovery and
reconstruction in dimension d = 2s to **one sign condition** in
dimension 2s−1. Set i = s−1. On a centered simplicial polytope of
dimension 2i+1, the form (−1)^i deg(ℓ a²) must be positive for every
nonzero degree-i class a killed by ℓ². This odd-dimensional
Hodge–Riemann statement remains open in Lean.

The boundary complex consists of the exposed proper faces. Full affine
dimension means that the span of the coordinate rows and the constant
row has dimension d+1. The proof permits different complexes in the
reconstruction statement.

[Given](KiwiLean/R420/Given.lean) uses socle duality in both dimensions,
injectivity of ℓ² in degree s−1 and injectivity of ℓ on each vertex
times degree s−1. [Duality](KiwiLean/R420/Duality.lean) supplies the
socle hypotheses. [FigureSlice](KiwiLean/R420/FigureSlice.lean)
constructs the projection to the vertex figure and preserves ℓ.
[LocalToGlobal](KiwiLean/R420/LocalToGlobal.lean) sums the positive
contributions of the figures to prove injectivity from the sign condition.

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
[graph hypotheses](KiwiLean/R420/PolyGraph.lean). [MovingProduct](KiwiLean/R420/MovingProduct.lean)
constructs the lift from the multiplication charts. [MakeChart](KiwiLean/R420/MakeChart.lean)
builds those charts in the face ring using the degree-two presentation
and invariance of the invisible rows under translation.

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

[GivenDetection](KiwiLean/R420/GivenDetection.lean) chooses a new
interior origin on the separating hyperplane. [SectionFrame](KiwiLean/R420/SectionFrame.lean)
realizes its zero section as another centered simplicial polytope.
[Exclusion](KiwiLean/R420/Exclusion.lean) rules out the separating
height using only duality on that section. This avoids a separate
lower bound theorem for its face numbers.

[ShellEval](KiwiLean/R420/ShellEval.lean) derives socle duality from a
shelling in both directions and compatible facet evaluations. [PolytopeSocle](KiwiLean/R420/PolytopeSocle.lean)
constructs these data in every dimension from the exposed faces and
full rank. [SignatureBound](KiwiLean/R420/SignatureBound.lean) bounds
the dimension of nonpositive subspaces of the signed pairing in even
middle degree.

[MiddleSignature](KiwiLean/R420/MiddleSignature.lean) derives the
even middle sign from the lower-degree signs and the Lefschetz
property using the facet count. [Inertia](KiwiLean/R420/Inertia.lean)
proves that the positive and negative indices of a continuous family
of symmetric forms are constant on a connected set of fixed rank.
[Circuit](KiwiLean/R420/Circuit.lean) shows that the classes in a
fixed degree annihilated by all vertices outside a circuit span at
most one dimension, and vanish when the circuit contains a small
enough nonface. [InertiaHR](KiwiLean/R420/InertiaHR.lean) characterizes the remaining
sign by equality of the negative index in one degree and the positive
index in the previous degree, assuming the two Lefschetz maps are
injective. The odd-dimensional sign remains open.

## Replay

From the repository root with the pinned toolchain, run

```bash
bash formalization/replays/check-top50-progress.sh R420
```

The generic theorems use only `propext`, `Classical.choice` and `Quot.sound`.
