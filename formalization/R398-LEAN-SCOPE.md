# R398: critical triangular-lattice one-arm and cluster diameter

The [optional Lean endpoint](optional/r398/KiwiLean/R398/SharpOneArm.lean)
checks the ranked exact scope. The model is fair, independent site
percolation on the unit triangular lattice. The origin is not conditioned
to have the chosen color.

- The absolute one-arm prefactor is positive. The relative power error is
  uniform over the stated finite simply connected hexagonal domains, in
  terms of conformal radius and without a domain diameter restriction.
- Euclidean and graph-distance arm radii have their corresponding conformal
  factors. For diameter, the checked event is the literal Euclidean
  diameter of the origin cluster exceeding the threshold, not a radius
  proxy. The theorem includes the logarithmic error, the constructive
  finite-grid normalization of the diameter constant, and the factor of
  two for the cluster of either color.
- This covers the one-arm/diameter example of Schramm's 2006 problem, not
  the separate pivotal example and not all arm events.
  The Cardy estimates are checked in the two separated marked windows
  used by this proof, not as a standalone all-quadrilateral theorem.

The pinned [replay instructions](optional/r398/README.md) rebuild the exact
Lean closure, including a conformal-chart adapter using the same attributed
optional TauCeti revision as R400. The ordinary Kiwi library is unchanged
as a build target. The optional audited endpoint uses only `propext`,
`Classical.choice`, and `Quot.sound`.
