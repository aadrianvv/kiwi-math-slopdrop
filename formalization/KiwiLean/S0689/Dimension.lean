module

public import KiwiLean.S0689.FixedPoint
public import Mathlib.Topology.InductiveDimension.Functions
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace KiwiLean.S0689.Weighted

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Topology

theorem zeroDimensionalSpace_pi {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, ZeroDimensionalSpace (X i)] :
    ZeroDimensionalSpace (∀ i, X i) := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine IsTopologicalBasis.of_isOpen_of_subset (fun _ hU => hU.2)
    (isTopologicalBasis_pi fun _ => isTopologicalBasis_isClopen) ?_
  rintro _ ⟨U, F, hU, rfl⟩
  constructor
  · apply isClosed_set_pi
    intro i hi
    exact (hU i (Finset.mem_coe.mp hi)).1
  · apply isOpen_set_pi F.finite_toSet
    intro i hi
    exact (hU i (Finset.mem_coe.mp hi)).2

theorem zeroDimensionalSpace_prod (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [ZeroDimensionalSpace X] [ZeroDimensionalSpace Y] : ZeroDimensionalSpace (X × Y) := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine IsTopologicalBasis.of_isOpen_of_subset (fun _ hU => hU.2)
    (isTopologicalBasis_isClopen.prod isTopologicalBasis_isClopen) ?_
  rintro _ ⟨U, hU, V, hV, rfl⟩
  exact hU.prod hV

theorem hasSmallInductiveDimensionLE_one_prod_real (X : Type*) [TopologicalSpace X]
    [ZeroDimensionalSpace X] : HasSmallInductiveDimensionLE (X × ℝ) 1 := by
  refine .succ 1 (Set.image2 (· ×ˢ ·) {U | IsClopen U}
    (⋃ (a : ℚ) (b : ℚ) (_ : a < b), {Ioo (a : ℝ) b}))
    (isTopologicalBasis_isClopen.prod Real.isTopologicalBasis_Ioo_rat) ?_
  rintro _ ⟨U, hU, V, hV, rfl⟩
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hV
  obtain ⟨a, b, hab, rfl⟩ := hV
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hfrontier : frontier (U ×ˢ Ioo (a : ℝ) (b : ℝ)) =
      U ×ˢ ({(a : ℝ), (b : ℝ)} : Set ℝ) := by
    rw [frontier_prod_eq, hU.1.closure_eq, hU.frontier_eq, frontier_Ioo habR]
    simp
  change ZeroDimensionalSpace (frontier (U ×ˢ Ioo (a : ℝ) (b : ℝ)))
  rw [hfrontier]
  let _ : DiscreteTopology ({(a : ℝ), (b : ℝ)} : Set ℝ) := Finite.instDiscreteTopology
  have hprod : ZeroDimensionalSpace (U × ({(a : ℝ), (b : ℝ)} : Set ℝ)) :=
    zeroDimensionalSpace_prod U ({(a : ℝ), (b : ℝ)} : Set ℝ)
  exact (Homeomorph.Set.prod U ({(a : ℝ), (b : ℝ)} : Set ℝ)).hasSmallInductiveDimensionLT 1 |>.mpr hprod

theorem weightedNorm_eq_headSum_add_tailNorm (A : PositiveWeights) {k : ℕ → ℤ}
    (hk : SummableWeighted A k) (n : ℕ) :
    weightedNorm A k = (∑ i ∈ Finset.range n, weightTerm A k i) + tailNorm A k n := by
  exact (Summable.sum_add_tsum_nat_add n hk).symm

theorem sum_range_weightTerm_eq_of_headSeq_eq {A : PositiveWeights} {x y : Seq A} {n : ℕ}
    (hhead : headSeq A y.val n = headSeq A x.val n) :
    (∑ i ∈ Finset.range n, weightTerm A y.val i) = ∑ i ∈ Finset.range n, weightTerm A x.val i := by
  apply Finset.sum_congr rfl
  intro i hi
  have hv := congrArg (fun z : Seq A => z.val i) hhead
  simp [headSeq, head, Finset.mem_range.mp hi] at hv
  unfold weightTerm
  rw [hv]

theorem dist_le_tailNorm_add_tailNorm_of_headSeq_eq {A : PositiveWeights} {x y : Seq A} {n : ℕ}
    (hhead : headSeq A y.val n = headSeq A x.val n) :
    dist y x ≤ tailNorm A y.val n + tailNorm A x.val n := by
  calc
    dist y x ≤ dist y (headSeq A y.val n) + dist (headSeq A y.val n) x :=
      dist_triangle _ _ _
    _ = dist (headSeq A y.val n) y + dist (headSeq A x.val n) x := by
      rw [dist_comm y (headSeq A y.val n), hhead]
    _ = tailNorm A y.val n + tailNorm A x.val n := by
      rw [dist_headSeq A y.property n, dist_headSeq A x.property n]

theorem tailNorm_le_tailNorm_add_abs_norm_sub_of_headSeq_eq
    {A : PositiveWeights} {x y : Seq A} {n : ℕ}
    (hhead : headSeq A y.val n = headSeq A x.val n) :
    tailNorm A y.val n ≤ tailNorm A x.val n + |weightedNorm A y.val - weightedNorm A x.val| := by
  have hx := weightedNorm_eq_headSum_add_tailNorm A x.property n
  have hy := weightedNorm_eq_headSum_add_tailNorm A y.property n
  have hsum := sum_range_weightTerm_eq_of_headSeq_eq hhead
  have hd := abs_le.mp (le_refl |weightedNorm A y.val - weightedNorm A x.val|)
  rcases hd with ⟨hdl, hdu⟩
  linarith

noncomputable def coordNorm (A : PositiveWeights) (x : Seq A) : (ℕ → ℤ) × ℝ :=
  (x.val, weightedNorm A x.val)

theorem continuous_coordNorm (A : PositiveWeights) : Continuous (coordNorm A) := by
  apply Continuous.prodMk
  · exact continuous_pi fun i => continuous_seq_coord A i
  · simpa only [coordNorm, norm_seq] using (continuous_norm (E := Seq A))

theorem headSeq_eq_of_mem_pi_singleton {A : PositiveWeights} {x y : Seq A} {n : ℕ}
    (h : y.val ∈ (Finset.range n : Set ℕ).pi (fun i => {x.val i})) :
    headSeq A y.val n = headSeq A x.val n := by
  apply Seq.ext
  funext i
  by_cases hi : i < n
  · have hmem := h i (by simp [hi])
    have heq : y.val i = x.val i := by simpa using hmem
    simp [headSeq, head, hi, heq]
  · simp [headSeq, head, hi]

theorem isInducing_coordNorm (A : PositiveWeights) : IsInducing (coordNorm A) := by
  refine isInducing_iff_nhds.mpr fun x =>
    le_antisymm ((continuous_coordNorm A).tendsto x).le_comap ?_
  rw [Filter.le_def]
  intro s hs
  rw [Metric.mem_nhds_iff] at hs
  obtain ⟨ε, hε, hsub⟩ := hs
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (tendsto_tailNorm A x.val) (ε / 4) (by positivity)
  have hnx := hn n le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailNorm_nonneg A x.val n)] at hnx
  let V : Set ((ℕ → ℤ) × ℝ) :=
    ((Finset.range n : Set ℕ).pi (fun i => {x.val i})) ×ˢ
      Metric.ball (weightedNorm A x.val) (ε / 4)
  have hVopen : IsOpen V := by
    apply IsOpen.prod
    · exact isOpen_set_pi (Finset.range n).finite_toSet (fun _ _ => isOpen_discrete _)
    · exact Metric.isOpen_ball
  have hxV : coordNorm A x ∈ V := by
    simp [coordNorm, V, Metric.mem_ball, hε]
  apply Filter.mem_comap.mpr
  refine ⟨V, hVopen.mem_nhds hxV, ?_⟩
  intro y hy
  apply hsub
  rw [Metric.mem_ball]
  change y.val ∈ (Finset.range n : Set ℕ).pi (fun i => {x.val i}) ∧
    weightedNorm A y.val ∈ Metric.ball (weightedNorm A x.val) (ε / 4) at hy
  rcases hy with ⟨hyHead, hyNorm⟩
  have hhead := headSeq_eq_of_mem_pi_singleton hyHead
  have htailY := tailNorm_le_tailNorm_add_abs_norm_sub_of_headSeq_eq hhead
  have hdist := dist_le_tailNorm_add_tailNorm_of_headSeq_eq hhead
  rw [Metric.mem_ball, Real.dist_eq] at hyNorm
  linarith

theorem hasSmallInductiveDimensionLE_one_seq (A : PositiveWeights) :
    HasSmallInductiveDimensionLE (Seq A) 1 := by
  let _ : ZeroDimensionalSpace (ℕ → ℤ) := zeroDimensionalSpace_pi
  exact (isInducing_coordNorm A).hasSmallInductiveDimensionLE
    (hasSmallInductiveDimensionLE_one_prod_real (ℕ → ℤ))

theorem hasSmallInductiveDimensionLE_one_greedyRange
    {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (_hMε : M * ε < 1 / 8) :
    HasSmallInductiveDimensionLE (Set.range (greedyMap hp0 hp hM hratio hε)) 1 := by
  let _ : HasSmallInductiveDimensionLE (Seq A) 1 := hasSmallInductiveDimensionLE_one_seq A
  infer_instance

theorem hasSmallInductiveDimensionLE_one_relations_quotient
    {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) :
    HasSmallInductiveDimensionLE (Seq A ⧸ relations p A) 1 := by
  let _ : HasSmallInductiveDimensionLE (Set.range (greedyMap hp0 hp hM hratio hε)) 1 :=
    hasSmallInductiveDimensionLE_one_greedyRange hp0 hp hM hratio hε hMε
  exact (greedyRangeQuotientHomeomorph hp0 hp hM hratio hε hMε).hasSmallInductiveDimensionLE 1 |>.mp
    inferInstance

theorem smallInductiveDimension_le_one_relations_quotient
    {p : ℕ → ℤ} {A : PositiveWeights} {M ε : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hε : 0 < ε) (hMε : M * ε < 1 / 8) :
    smallInductiveDimension (Seq A ⧸ relations p A) ≤ 1 :=
  smallInductiveDimension_le_iff.mpr
    (hasSmallInductiveDimensionLE_one_relations_quotient hp0 hp hM hratio hε hMε)

#print axioms KiwiLean.S0689.Weighted.isInducing_coordNorm
#print axioms KiwiLean.S0689.Weighted.hasSmallInductiveDimensionLE_one_seq
#print axioms KiwiLean.S0689.Weighted.hasSmallInductiveDimensionLE_one_relations_quotient
#print axioms KiwiLean.S0689.Weighted.smallInductiveDimension_le_one_relations_quotient
#print axioms KiwiLean.S0689.Weighted.zeroDimensionalSpace_pi
#print axioms KiwiLean.S0689.Weighted.zeroDimensionalSpace_prod
#print axioms KiwiLean.S0689.Weighted.hasSmallInductiveDimensionLE_one_prod_real

end

end KiwiLean.S0689.Weighted
