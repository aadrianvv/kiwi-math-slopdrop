# Physical positive-pivotal cost: arbitrary annular arity, either wall, both global gates

Full native Lean 4.35.0 strict results for the first 8 files in this package. The original annular k-white/two-black positive pivot on the true full Bernoulli lattice has both a compressed bulk-depth cap (exact four-arm exponent from smaller physical four and six powers) and a disjoint compressed wall cap (any strict subexponent of the smaller true three-arm power). The law of their intersection factors; the constants depend on k but not on the number of grid scales. The true two global k+2-arm end caps are independent of any intermediate test. A simultaneous rank induction now only requires the actual positive site-sum on hard queries; no unknown query of equal rank is assumed. The finite-site geometry uses vertex Menger and the first four→six exponent gap. The paper precedent for first defect, inner four and outer six, is Nolin, *Near-critical percolation in two dimensions*, Prop. 17 and proof of Thm. 26 (https://arxiv.org/pdf/0711.4948). This formalization is not an independent discovery of the nearcritical comparison theorem.

Checks (`-DwarningAsError=true --error=hasSorry`, strict original imports/sources expanded solely to avoid duplicate cold compilations):

```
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
'KiwiLean.R404.Triangular.ArmMenger.local_bulk_and_wall_price' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.raw_phase_to_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.raw_three_to_grid' depends on axioms: [propext, Classical.choice, Quot.sound]

'KiwiLean.R404.Triangular.ArmMenger.clip_inner_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.clip_outer_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.annular_gated_local_price' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.annular_inner_local_price' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.annular_outer_local_price' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.dyadic_bracket' depends on axioms: [propext, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.flag_subset_edgeCap' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.boundary_sides_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.one_defect_edge_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.absorb_one_transition' depends on axioms: [propext, Classical.choice, Quot.sound]

'KiwiLean.R404.Triangular.ArmMenger.lower_outer_rank' depends on axioms: [propext, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.simultaneous_annular_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.clip_inner_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.clip_outer_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.annular_gated_local_price' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.annular_inner_local_price' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ArmMenger.annular_outer_local_price' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

Not included in this certification: placement/rounding and summing all sites in the upper derivative; external critical four/six estimates or convergence of global nonzero-tilt ensembles. The subsequent three-from-smaller, corner, quantitative rounding, and primary critical ratio sources are draft here, not part of these strict audits. No badge change.
