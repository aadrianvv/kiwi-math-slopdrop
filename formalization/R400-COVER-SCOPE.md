# R400: exact holomorphic Goldberg constant and extremizers

[The checked endpoint](optional/r400/KiwiLean/R400/BEGoldberg.lean)
proves that the unrestricted holomorphic constant A₂ is the exact
Bergweiler–Eremenko covering parameter μ. It proves attainment and
the equivalence between being an extremizer and agreeing on the disk
with a rotation of the covering or its complement. The covering,
its real symmetry and the strict estimate μ < 1/39 are proved, not
assumed. This endpoint uses the
[pinned optional replay](optional/r400/README.md).

[The class](KiwiLean/R400/GoldbergClass.lean) counts every zero and
one-point with its analytic multiplicity. For a finite marked set
with positive unequal totals, the [small-radius reduction](KiwiLean/R400/GoldbergSharp.lean)
applies the existing arithmetic and monodromy proof. If the radius
is at most 1/39, the two totals must be 1 and 2 in some order.
[The exact order bridge](KiwiLean/R400/GoldbergCountedOrders.lean)
then handles both distinct and repeated one-points. The companion
theorem also gives the fixed-count pseudohyperbolic minimum, including
the real class, and characterizes every equality case.

This does not certify the displayed decimal approximation, Goldberg's
separate polynomial identity A₄ = A₂, or values for all prescribed
pairs of counts.

## Normalized comparison and equality

[The checked comparison](KiwiLean/R400/FixedOppositeRigidity.lean)
takes analytic pairs with exactly one double zero and one simple
one-point, at opposite marked points of the unit disk. If the
comparison pair has radius μ at most 1/39 and its punctured restriction
is a covering map, the other pair has radius at least μ. At equality
the maps agree throughout the disk. In particular two normalized
comparison covers in this radius range are unique.

The comparison derives the punctured lift, the absence of unmarked
critical points and the required common sheet; none is a separate
premise. This comparison theorem treats the normalized cover as an input.
The optional construction below supplies it.

From `formalization/`, with its existing pinned dependencies:

```sh
lake build +KiwiLean.R400.FixedOppositeRigidity:olean
```

[The fixed-count theorem](KiwiLean/R400/FixedCountSharp.lean)
extends this to actual maps with one zero and two one-points counted
with multiplicity. For a supplied small comparison cover it proves
attainment of the minimum pseudohyperbolic marked radius and the exact
rotation and recentering classification at equality. The two
one-points coalesce in an extremizer. The real version takes the
appropriate real symmetry of the supplied comparison map.

Replay this extension with
`lake build +KiwiLean.R400.FixedCountSharp:olean`.

## Exact construction at the quadrilateral parameter

[The optional covering endpoint](optional/r400/KiwiLean/R400/BEActualCover.lean)
constructs a real normalized holomorphic covering for some quadrilateral
parameter (a>1), with the exact defined marked radius and the required
analytic orders. The ordinary Kiwi modules construct the reflected tile,
its boundary and cover charts, and prove that the local inverse sections
give an unramified covering. The only external source used is the
historical TauCeti Jordan-domain boundary extension, with an explicit
[credit and pinned replay](optional/r400/README.md). Nothing is vendored
and the default project has no new dependency.

## Strict comparison with 1/39

[The small-cover endpoint](optional/r400/KiwiLean/R400/BEActualSmallCover.lean)
constructs a covering with the same properties and proves that its
parameter is strictly below 1/39. The inverse chart on the closed
upper half of the model extends across the real seam by reflection.
The squared disk coordinate realizes the two arcs of the harmonic
comparison. The [rational barrier](KiwiLean/R400/BERealBarrier.lean)
is at least its center value everywhere on that seam, so the exact
position of the zero need not be assumed.
