# R404: unconditional finite-cluster relative central stability

For triangular site percolation, put q(p,n) = P_p(|C(0)|=n). There exists K>0 such that q(1/2,n) ≥ exp(−K√n log n) for all sufficiently large n. For every p_n∈[0,1] with n^(3/4)√(log n) |2p_n−1|→0, q(p_n,n)/q(1/2,n)→1. Both endpoints are now **unconditional**; neither takes an arm exponent, domain/crossing convergence or a cluster-size tail premise.

The native join uses the strict symmetric 803:1 ordinary rectangle lower, translated annular open circuits, exact color reflection, sealed-arm event independence, quadratic-band atom, genuine corner gluing, and finite entropy comparison. This delicate smaller window is not the ranked n^(36/91) full profile, so rank #7 remains open in Lean.

Sources: this join d236d20b687584b88a2f021b94fbf428f12a1ddb; preceding receipt c2d5f27a62b1a3b3f5b886381928374edf4793ac. Standalone native aggregate SHA256 04ed29e2377087c53c08c22ae0d46d3f55e75c41a9288dbe1790370ca56c6936. Complete original strict outputs under Lean -j1 -DwarningAsError=true --error=hasSorry, exit 0:

```text
'KiwiLean.R404.Triangular.AnimalJoin.touching' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnimalJoin.unique_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnimalJoin.encode_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnimalJoin.boundary_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnimalJoin.cluster_supermultiplicative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.positive_exact_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.IntervalSmoothing.quadratic_size_allocation' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.IntervalSmoothing.root_log_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.CoarseEntropy.crossing_le_entrance_arms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.CoarseEntropy.arm_gives_sites' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.CoarseEntropy.sealed_arm_cardinality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.CoarseEntropy.finite_quadratic_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.finite_entropy_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.entropy_ratio_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.CoarseEntropy.floor_from_coarse_rectangles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.CoarseEntropy.true_central_of_coarse_rectangles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.CoarseEntropy.critical_exp_root_log_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.CoarseEntropy.central_relative_three_quarters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
