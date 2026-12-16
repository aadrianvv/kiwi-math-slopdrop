# R403: convex domains and exponential Riesz bases

[The checked stationary argument](KiwiLean/R403Stationary.lean) proves
the [two-order argument in §2](../results/analysis-probability-and-optimization/r403-riesz-bases-convex-domains/PROOF.md#2-nonpolytopes-commute-two-limits-only-on-feasible-rays):
under the supplied stationary spectral comparison, all radial cones
of the convex body are closed. This includes the conull grid
selection, strict inclusion of the limiting symbols, and the
contradiction for nested projections.

The stationary comparison is an explicit input. This file does not
construct it from a Riesz basis or check the remaining geometric,
facet symmetry or sufficiency steps.

From `formalization/`:

```sh
lake build +KiwiLean.R403Stationary:olean
```

[The polytope criterion and conclusion](KiwiLean/R403Polytope.lean)
also check the closed-radial-cones direction of the cited
Shapiro–Nemirovski criterion and conclude that the compact convex body is
the convex hull of a finite set, under the same stationary comparison.
This conclusion does not include facet symmetry or the planar iff.
Replay with `lake build +KiwiLean.R403Polytope:olean`.

## Opposite supporting planes

[The paired-support theorem](KiwiLean/R403SupportingPlanes.lean)
derives a finite halfspace representation from the compact convex body
and the already proved radial criterion. Starting with any supporting
plane containing a relatively open patch, the same stationary
comparison gives a distinct, parallel, opposite supporting plane
also containing a relatively open patch. No list of facets, finite slab,
or two-sided limit estimate is supplied.

The [operator exchange](KiwiLean/R403Exchange.lean) and
[fiberwise limit](KiwiLean/R403FacetExchange.lean) modules verify the
projection step. They do not prove the global tangential trace and
equal-facet-area argument, central symmetry, planar sufficiency, or the
separate assertions in [FACETS](../results/analysis-probability-and-optimization/r403-riesz-bases-convex-domains/FACETS.md).
The stationary comparison is still supplied. Replay with
`lake build +KiwiLean.R403SupportingPlanes:olean`.

## Trace and opposite-facet areas

[The twisted trace theorem](KiwiLean/R403TwistedTrace.lean) checks
the norm identity from Part I, §5, using two Schwartz tests followed
by vector-valued Plancherel. It takes the tangent covariance as explicit
operator data and requires both column integrals finite.
[The field trace](KiwiLean/R403FieldTrace.lean) obtains the adjoint
column by duality rather than supplying a trace identity.

[Plane spectral mass](KiwiLean/R403PlaneMass.lean) computes the two
column energies using the actual patches. Compactness makes both
finite. [Area balance](KiwiLean/R403AreaBalance.lean) then proves
that the relatively open patches on the two opposite supporting
planes have equal tangent Lebesgue volume. It uses explicit
`Slab.PlaneSystem` data for both orientations: an invariant-space
inclusion, normal phase, field of exchanges, and tangential
covariance. Neither the area equality nor the needed trace identity
is an input. The construction of those data from a Riesz basis and
central symmetry are still open here; Part II is not claimed.

Replay with `lake build +KiwiLean.R403AreaBalance:olean`.

## From balanced sections to central symmetry

[Closed-section balance](KiwiLean/R403ClosedSections.lean) bridges
relative open patches and closed supporting sections. The
[covariant-plane theorem](KiwiLean/R403CovariantPlanes.lean) builds
the global exchange from the stationary comparison, without a
supplied measurable field of exchanges. The input still contains
the pre-exchange twisted commutations, level inclusion and phase
maps, and the invariant unit atom.

[The finite-hull symmetry theorem](KiwiLean/R403Symmetry.lean)
takes a compact convex finite hull with interior and balanced
opposite sections, and proves central symmetry. Its proof obtains
a volume variation estimate by disjoint strips and uses the
already bundled, attributed Brunn–Minkowski inequality. The
equality argument is proved using cut quantiles; neither
Minkowski uniqueness nor an equality case of Brunn–Minkowski is
assumed. [The combined result](KiwiLean/R403CovariantSymmetry.lean)
proves polytopality and central symmetry from the specified
stationary and covariant data.

This is not yet a proof from the original exponential Riesz-basis
hypothesis. Neither the basis-to-stationary construction nor
planar sufficiency is included.

Replay with `lake build +KiwiLean.R403CovariantSymmetry:olean`.

[Translation covariance](KiwiLean/R403TranslationPlane.lean) removes
the supplied commutations with all cutoffs: shifted scalar spectral
measures and uniqueness of characteristic functions give the
commutation with spectral projections from the spectral moments.
The commutation with the approximate projection follows from the
original multiplier formula. The underlying action and phase input
and the main estimate from a Riesz basis remain to be supplied.

[The planar geometric converse](KiwiLean/R403Zonotope.lean) proves
that every centrally symmetric two-dimensional polygon with
interior is an actual finite Minkowski sum of segments, up to
translation. [Edge erosion](KiwiLean/R403EdgeErosion.lean) supplies
the inductive decomposition. This is the geometric hypothesis
for planar sufficiency; the analytic Riesz-basis existence theorem
for zonotopes is not checked in this packet.

Replay with `lake build +KiwiLean.R403TranslationPlane:olean +KiwiLean.R403Zonotope:olean`.
