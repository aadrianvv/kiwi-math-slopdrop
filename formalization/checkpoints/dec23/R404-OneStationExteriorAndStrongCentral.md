# R404: two actual-scale results, not the full ranked profile

## Critical finite volume and the true central ratio
With the sole analytic input `Tendsto (r ↦ r^(5/48) diskProb r) atTop (𝓝 c)` for some c>0, the native proof proves all of the following about the literal triangular Bernoulli cluster of 0:
* The finite-volume tail (excluding the infinite cluster) is bounded above and below by positive multiples of n^(-5/91). These are bounds, not a prefactor limit.
* For every sufficiently large integer n, q(n)=P_{1/2}(|C(0)|=n) ≥ n^(-H) for a finite H≥0. This intentionally does not assert H=96/91.
* If |2p_n−1| sqrt(n log n)→0, then P_{p_n}(|C(0)|=n)/q(n)→1, with no regularization or additive error. This is a true central subwindow, not the complete n^(-36/91) Stauffer window.

The proof composes the true finite-tail lower and upper (single sealed reservoir and clipped finite moment), genuine first-difference bound, and rooted-animal gluing plus interval allocation before applying the quantitative change of measure. No geometric four-arm, Nolin, GPS, tail, or pointwise q floor is an assumption of `central_relative_from_actual_disk`. R398 supplies the disk-amplitude prior: `KiwiLean.R398.sharpOneArm` gives a `DiskPrefactor`, whose `.limit` gives the hypothesis. The thin optional cross-package import is kept separate until R398's full dependency cone is rebuilt with the same pins.

Native joint replay, Lean -j1 -DwarningAsError=true --error=hasSorry --stdin, exit 0. Driver including the actual two-sided tail join and original filtered local coefficients: SHA256 e8be6021c788565a247d8578364b16ea99594effc49c9118807f3224fec5ace0. It imports the strict `Dec23CriticalVolumeTail{Lower,Upper}` and `Dec23CriticalLocalUpper` objects. Source endpoint: ba8f3a3f5baf85f0c227cc37592fc8c1ceb2f3cb. The claims here cover the complete reported implications, not a cold rebuild of every parent .olean.

## Exterior without a Nolin correlation-length premise
At one *negative* physical GPS time, suppose the actual weak limiting state gives mass <1% to ONE fixed explicit axial quad crossing (its sides are the integer easy rhombus). Together with the sharp square four-arm amplitude, this implies the original R404 all-p/all-scales open-or-closed exponential estimate. An arbitrary compact set does **not** need to be path connected: an actual open *discrete* walk sweeps its neighbor segments through the true Voronoi cells, giving the compact crossing used in this one direction. The limiting event is closed, so no boundary-null assumption is necessary. Three dyadic amplification steps turn 1% into the finite-size threshold, and comparison of literal site laws and clocks covers every bias. Finite-time rarity is an explicit single scalar input, not a consequence of weak convergence alone. No Cartesian/axial identification is silently made. [GPS, §10.2](https://arxiv.org/pdf/1305.5526#page=57), uses a Cartesian hard rectangle in its correlation-length discussion; a formal cross-shape conversion or proof of the required axial rarity is still a separate input.

The independently verified separated-arm route requires only a lower comparison for genuine opposite-side four-arm landings in the central square, while all small easy tests are nontrivial. Finite Russo and actual m² central sites deduce the bound before the length passes order |p−1/2|^(-4/3), and three physical geometry/finite-size modules give the exterior. No Kesten product, independent single small test, or all-p all-scale tail is assumed. The local landing comparison is an actual remaining geometric input; because opposite-side arms characterize a pivotal site in the interior, this is **not** presented as a proof of all the arm-separation theorems.

Native joint replay `exterior_from_one_negative_state`, including the separate landing route: 31 inventories, strict exit 0, same options, driver SHA256 91ad737cea74d44b73eb81656befb678cdd776dca2433718864fb082acefedb4. Bulk endpoint bf4a6db1a45e696fa060ee103d9350166a6f3aa8; one-probe endpoint 0a1769b6729d497f29e0991be58a68fd4dbdcb6d. The single negative-time rarity is not the whole GPS trajectory. Neither result earns a full R404 badge.

<details><summary>Exact central-run axiom audit</summary>

```text
'KiwiLean.R404.Triangular.RecordCross.critical_finite_tail_two_sided_from_disk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.AnimalJoin.touching' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnimalJoin.unique_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnimalJoin.encode_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnimalJoin.boundary_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnimalJoin.cluster_supermultiplicative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.IntervalSmoothing.interval_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.IntervalSmoothing.bounded_allocation' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.IntervalSmoothing.eventual_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.central_ratio_of_polynomial_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.positive_exact_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.central_unregularized_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.central_unregularized_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.finite_size_positive_in_every_late_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.critical_polynomial_of_disk_and_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.central_relative_of_disk_and_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.critical_polynomial_from_eventual_tail_and_first_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.true_central_of_eventual_tail_and_first_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.critical_polynomial_floor_from_disk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.central_relative_from_actual_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
```
</details>

<details><summary>Exact exterior-run axiom audit</summary>

```text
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
'KiwiLean.R404.Triangular.Nolin.four_landings_make_pivotal' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.landed_sum_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.good_guard_gives_russo_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.Nolin.one_easy_scale_of_landed' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.outside_decay_from_landed_bulk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.Nolin.outside_from_critical_disk_and_landing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private._stdin.0.KiwiLean.R404.Triangular.Nolin.scale3_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.Nolin.near_seed_of_one_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.exterior_from_one_time_one_quad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private._stdin.0.KiwiLean.R404.Triangular.GPSPlane.easy_region_convex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.GPSPlane.actual_rhombus_crosses_station' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.GPSPlane.easy_le_station' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.GPSPlane.measured_easy_of_weak_station' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.GPSPlane.exterior_from_one_weak_station' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.GPSPlane.radius_clock_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.GPSPlane.exterior_from_one_negative_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
</details>
