# R404: from ordinary critical clusters to marked rectangle prices

Status is per theorem, not per file count. This is a research branch, not a full Lean badge.

## What the ordinary source says

Camia–Conijn–Kiss, [*Conformal measure ensembles for percolation and the FK-Ising model*, Lemma 4.18](https://arxiv.org/abs/1507.01371) and [Theorem 7.1](https://arxiv.org/pdf/1507.01371#page=31), give different inputs. Lemma 4.18 names a rectangle in the physical complex plane; an axial rectangular slice of the triangular lattice is generally a Euclidean *rhombus*. Do not identify those just by shearing. Theorem 7.1 allows any fixed bounded simply connected domain with piecewise smooth boundary, including these rhombi. It applies to a full-plane coupling with almost-sure convergence of the quad configuration and interface loops. It then gives convergence **in probability**, not almost surely, of the ordinary macroscopic cluster list on each fixed domain. It does not choose a new coupling per rectangle. The microscopic sets are ordinary connected clusters on the enclosing dual-circuit approximation with closed boundary condition; there are no wired shortcuts via the complement. The presentation is red; the proof orients both red and blue interfaces. For a two-colour application the reversed test must use the *literal complement of the same sample*, not an independent sample with the same Bernoulli marginal.

[CCK Theorem 4.20](https://arxiv.org/pdf/1507.01371#page=23) explicitly checks their Assumptions I–IV for critical triangular site percolation: domain Markov, strong positive association, RSW, and the conformally invariant interface-loop scaling limit of Camia–Newman. Neither the absolute four-arm prefactor nor a signed near-critical law is part of those four assumptions. This is not a circular use of either of the rank-seven targets. The circle/arc and signed-time priors occurring in other proof routes are not among the assumptions of the component-list reduction. But the ordinary unmarked scaling theorem itself is a prior until proved natively.

## The physical objects that matter

* CCK's diameter cutoff is applied to the union of **closed Euclidean hexagons**, using the Cartesian sup metric. Applying the same numeric cutoff to just the lattice centres can select different components. The checked proof retains the whole-hex-selected component IDs and only then takes the clouds of the same vertices. No no-atom claim for the selected diameter is used.
* Nonempty retained physical components are connected. In the actual padded enumeration, the padding is the disconnected pair {(-1/2,0),(1/2,0)}. It has a fixed positive distance from every connected component. Thus convergence in probability of coordinates yields matching of all retained components; we do not assume convergence of their counts or independence of their readouts.
* Distinct integer terminal rectangles have an axial separation at least one in some coordinate. On dilations in (3/4,1), and for sufficiently thin positive apertures, every contributing connecting component necessarily survives cutoff 1/8. Exceptional apertures for the limiting score are avoided, not declared absent.
* Given an open set enclosed by a plotted dual circuit, an exposed inside/outside pair of neighbouring sites has its straight centre segment intersecting the true frontier. Thus its shared Voronoi side is uniformly within 5/(3N) of that frontier. Directed convergence of actual circuit traces, including ordinary uniform convergence modulo a reparametrization, suffices; one need not identify a particular parametrization with the sequence of all sides.
* The domain in the source is selected by an enclosing dual circuit minimizing a distance to the true boundary. It is not simply declared equal to the raw integer rectangle. Actual enclosure plus convergence of exposed dual edges implies inner and outer buffered inclusions. The independent sharp Hausdorff calculation is for the specifically indicated norms; it does not identify a Fréchet or spherical minimizer.

## Why unrelated query translations would be a mistake

In the comparison argument, a single local unmarked read may be recentered at its own box midpoint by exact Bernoulli translation invariance. The original *joint* finite programs must stay on the original common random field. The translations are used only to compare **individual** bounding probabilities. A good common dilation makes all of these upper-minus-lower gaps small. The identity floor(s·ceil(k/s))=k for 0<s≤1 returns from that dilation to all microscopic sizes, without invoking conformal invariance or equality of nonuniformly translated joint laws. Independent artificially chosen translations of the members of a panel, or confinement to a non-cofinal sparse mesh subsequence, would not suffice.

## Exact checkpoints

* `025787615ff9c615cb5154e50f976d39d181e1f9`: full hex footprint selection and its transfer to retained centre clouds.
* `f30dd1f929413d928f41ea09a48e4d34ee72ba6b`: `canonical_read_limit`, `one_critical_hex_read`, literal-coordinate/radius checks.
* `4a638b1416b48f6d6df3290784356f5a95230efe`: `finite_open_from_full_hexes`, finite arbitrary two-colour Boolean programs of open apertures on possibly overlapping **raw** rooms from ordinary whole-hex lists on those rooms.
* `cc21dd1600ad30f1ab84016d43479a59e68a0103`: `buffered_from_boundary`, `canonical_local_price`, `actual_dilated_port`, and `every_enclosure_exposes_tip`.
* This checkpoint: `finite_open_from_ordinary_rectangles` handles full-sequence finite Boolean programs on raw boards, supplied only the fixed-cutoff ordinary unmarked laws on arbitrarily chosen buffered digitizations. `provider_of_enclosures` reduces the geometric part of that supply to actual enclosed sites and exposed edges approaching the smooth wall. `rational_raw_bracket` uses only the individual rationally scaled marginal prices when recentering; its reference read and the raw reads remain on the same field.

Each accompanying TSV records source, object and dependency keys from strict pinned Lean; a checked conditional theorem is not a proof of its assumptions.

