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
premise. Existence of the comparison cover with the required
normalization is still an input. This does not certify the exact
Goldberg constant or the full ranked claim.

From `formalization/`, with its existing pinned dependencies:

```sh
lake build +KiwiLean.R400.FixedOppositeRigidity:olean
```
