# R404: anchored versus variable annulus powers

This is a checkpoint, not completion of rank 7 or of native Nolin. The fixed-start four-arm exponent is 5/4; variable-inner four needs only exponent 1, and six needs 5/2. For an anchored target the actual two global gates and local bulk ball therefore cost T^{-1} d^{-3/2}; the planar site sum is O(T^{-1/2}), exactly T^{3/4} T^{-5/4}. Initial four is only from one starting index; after the first defect all surviving segments are six. All weak powers used can be obtained from DGLZ Lemma 2.6(3) with genuine positive exponent slack, and the sharp fixed-start upper is (1.6). No assertion that a citation is itself a Lean proof. 

## Native results

Lean 4.35.0, --error=hasSorry -DwarningAsError=true, no nonstandard axioms. Original source-expanded computation:

```
'KiwiLean.R404.Triangular.ArmMenger.single_prefix_run_power' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.lower_outer_rank' depends on axioms: [propext, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.simultaneous_annular_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.simultaneous_weighted_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

'KiwiLean.R404.ArmScaleCost.two_pole_summation' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.ArmScaleCost.square_corner_weight_sum' depends on axioms: [propext, Classical.choice, Quot.sound]

'KiwiLean.R404.Triangular.ArmMenger.compressed_actual_flag' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.local_bulk_annular_pivot_price' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.clear_annulus_from_inventory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.compressed_edge_flag' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.local_wall_annular_pivot_price' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.raw_phase_to_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.raw_three_to_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.dyadic_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.exponent_grid_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.mul_depth_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]

```
The actual two-wall site-placement source, before the optional extra symmetric-depth lemma was added, checked with:

```
'KiwiLean.R404.Triangular.ArmMenger.cornerGap_at_most_inner_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.radial_depth_is_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.bulk_site_placement' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.inner_site_placement' depends on axioms: [propext, Classical.choice, Quot.sound]

```

The single-start local physical specialization, the true smaller-rank triple-via-FourReady and aperture join, concrete mixed global gate estimates, critical anchored paper initialization, dyadic real-distance pricing, and wall-sum assembly are in progress. Source-only items have no individual claim of verification. No main badge.
