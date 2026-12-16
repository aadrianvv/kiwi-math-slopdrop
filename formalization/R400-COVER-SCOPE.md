# R400: normalized comparison and equality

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

This discharges the small-cover premise. The unrestricted ranked
claim still requires assembling the count reduction and the equality
classification with this construction.
