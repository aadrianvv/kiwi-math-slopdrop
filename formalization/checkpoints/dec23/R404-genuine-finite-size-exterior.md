# R404 · a genuine finite-size criterion for the two physical outside observables

**Status.** Fully strict for the displayed reduction; not full Stauffer and no badge. No all-scale off-critical crossing inequality, independent correlation-length lower bound, or far-from-critical control is assumed. The actual global near-critical trajectory, other geometric priors, and end-to-end replay are separate.

For every Bernoulli parameter let Q(n) be the actual probability of a horizontal crossing of the axial n-by-2n rectangle. Cropping yields two disjoint site supports separated by one column, and subdivision in the transverse direction gives Q(2n+1) ≤ 81 Q(n)^2. From a single 81 Q(n) ≤ exp(−1) the native proof gets Q(m) ≤ exp(−m/[2(n+1)]) for every integer m≥n, including intermediate nondyadic scales. Both the manuscript’s narrow open and wide closed rectangle events are bounded by 29 times the corresponding minority Q via full-plane Bernoulli reflection and the same transverse decomposition. A single measured scale in a punctured neighborhood then gives the original OffCriticalCrossingDecay at *every* p≠1/2, by monotonicity of actual site variables away from criticality. 

The terminal, outside_from_nolin_square_seed, takes the true centered sharp four-arm disk law, only the upper Kesten product, and Nolin’s one easy crossing at the literal first small square. It does not claim either primary theorem independently. The [single-scale estimate (7.22)](https://arxiv.org/pdf/0711.4948#page=57) is the relevant part of Nolin; the classical exponential conclusion later on the same page is reproved rather than used. The lower ordered rhombus four arm used in the Kesten comparison is proved from the original single-hexagon disk arms with their cyclic order, not an unordered-arm assertion.

Checked with Lean -j1 -DwarningAsError=true --error=hasSorry --stdin. The driver inlined unchanged upstream declarations where cold module objects were unavailable, including original exact crossing and normalization definitions. This is a joint checked inlined replay, not an independent fresh rebuild of the entire .olean cone. Driver SHA256 4a68058ffdb2cc364bc5f1c9754c94458b93dfcf7e9ffd0f3f58bf133a756f1e. Sources: cf35335e7986c4eccc916730d4833ff3f80b4614, bc7418392d3c6c9c8e597e5735851af0d835e604, 983138d993c55bdfdd5ad35b9b3cd297afd816e3, fae4e7e6706ee615cc9fe078e38038fee1e54b3e.

```text
EXIT=0
'KiwiLean.R404.Triangular.Nolin.single_disk_subset_alternating_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.Nolin.critical_ordered_lower_of_disk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.Nolin.upper_characteristic_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.siteLaw_real_mono_of_increasing' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.siteLaw_real_antitone_of_decreasing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.Nolin.crossing_tall_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.tall_crossing_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.easy_cross_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.KiwiLean.R404.Triangular.Nolin.dyadic_easy_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.Nolin.exponential_above_small_easy' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.both_tests_from_easy' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.easy_seed_all_probabilities' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.outside_decay_from_one_measured_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.Nolin.near_seed_of_upper_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.outside_from_nolin_square_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
