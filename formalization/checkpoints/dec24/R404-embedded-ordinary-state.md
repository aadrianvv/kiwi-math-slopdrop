# R404: read full embedded-square configurations without identifying the quad spaces

Partial Lean checkpoint. No ranked badge, no assumption of independence, and no new percolation theorem is claimed here.

Schramm and Smirnov, [§1.3](https://www.unige.ch/~smirnov/papers/glue-j.pdf#page=5), use the uniform topology on parametrized embedded unit squares; a crossing is a compact connected set meeting the two marked sides. These modules distinguish this from our redundant family of global chart quads.

* `Dec24EmbeddedTestProjection` constructs the continuous injection of **each individual square** from the global chart into the plane and the continuous **map of test spaces**; its range and both sides coincide exactly with the chart rectangle and sides. The map between the two spaces of test records need not be injective.
* `Dec24EmbeddedHardGuard` constructs an actual open neighborhood of a harder chart in the space of **all** square embeddings, whose every colored compact continuum crossing crosses a fixed easier chart. Arbitrary perturbed embeddings need not be extended to plane homeomorphisms.
* `Dec24PhysicalRestrictionGraph` proves that every pair in the closure of matching finite records reads the same crossings on embedded native charts, from these one-sided guards and agreement on finite observations. No metametric identification or two-sided change-of-chart assumption is required.
* `Dec24CompactGraphLaw` lifts an ordinary probability law along a continuous injective compact record. `Dec24HereditaryRestriction` gives a separate, direct continuous restriction where preservation of the strict order is already available.
* `Dec24ContinuityPencils` and `Dec24PaddedContinuityQuads` prove availability of a common countable dense family of boundary-null tests for countably many external observations, without an individual crossing probability for each test. This is an alternate route rather than another assumption.

Strict Lean 4.35.0, mathlib `56a00585`, errors on warnings and `sorry`. Seven new sources; combined source/object/dependency audit 13/13, digest `c26efc39560d0f21065ddca234fe333bcda99d5530ea3101d7f00921335679f6`. Reported endpoint axioms: propext, Classical.choice, Quot.sound. External near-critical path convergence, vertex-counting area inputs, and the ranked cluster-profile theorem are not proved by these modules.