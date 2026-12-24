import KiwiLean.S0005.EndDecoder

/-! # Measurable recovery from almost sure path properties -/
noncomputable section
namespace KiwiLean.S0005.Ends
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal
set_option autoImplicit false

theorem compact_cover_of {P : PathSpace → Prop} {μ : Measure PathSpace} [IsFiniteMeasure μ]
    (good : ∀ᵐ w ∂μ, P w) :
    ∃ K : ℕ → Set PathSpace, (∀ n, IsCompact (K n)) ∧
      (∀ w ∈ ⋃ i, K i, P w) ∧ ∀ᵐ w ∂μ, w ∈ ⋃ i, K i := by
  obtain ⟨N,sub,m,z⟩ := exists_measurable_superset_of_null (ae_iff.mp good)
  choose K inc c b using fun n : ℕ => m.compl.exists_isCompact_sdiff_lt
    (measure_ne_top μ _) (show (n:ℝ≥0∞)⁻¹ ≠ 0 by simp)
  refine ⟨K,c,?_,?_⟩
  · intro w h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    by_contra ng
    exact inc i hi (sub ng)
  have a : ∀ᵐ w ∂μ, w ∈ Nᶜ := by simpa [ae_iff] using z
  have r : μ (Nᶜ \ (⋃ i, K i)) = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto ENNReal.tendsto_inv_nat_nhds_zero
    exact Eventually.of_forall fun i =>
      (measure_mono (sdiff_subset_sdiff_right (subset_iUnion K i))).trans (b i).le
  have e : ∀ᵐ w ∂μ, w ∉ (Nᶜ \ ⋃ i, K i) := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using r
  filter_upwards [a,e] with w h n
  exact by_contra fun k => n ⟨h,k⟩

theorem compact_cover {μ : Measure PathSpace} [IsFiniteMeasure μ]
    (good : ∀ᵐ w ∂μ, Good w) :
    ∃ K : ℕ → Set PathSpace, (∀ n, IsCompact (K n)) ∧
      (∀ w ∈ ⋃ i, K i, Good w) ∧ ∀ᵐ w ∂μ, w ∈ ⋃ i, K i := by
  exact compact_cover_of good

theorem recover_endpoint {μ : Measure PathSpace} [IsFiniteMeasure μ]
    (good : ∀ᵐ w ∂μ, Good w) :
    ∃ D : Trace → ℂ, @Measurable _ _ (borel Trace) _ D ∧
      ∀ᵐ w ∂μ, D (imagePath w) = w 1 := by
  obtain ⟨K,c,h,s⟩ := compact_cover good
  obtain ⟨D,m,r⟩ := inverse c h
  exact ⟨D,m,s.mono r⟩

#print axioms recover_endpoint
end KiwiLean.S0005.Ends
