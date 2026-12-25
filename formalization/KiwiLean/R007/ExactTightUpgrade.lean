import KiwiLean.R007.ExactWeakOrthants

/-! Compact containment for every size. Enlarge each eventual compact
set by finitely many compact sets controlling the initial measures. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal NNReal Topology

theorem upgrade_quarter_tightness {θ : ℝ}
    (tail : ∀ ε : ℝ, 0 < ε → ∃ K : Set LowTriple, IsCompact K ∧
      ∀ᶠ n in atTop, (weightedQuarterLaw θ n).toMeasure Kᶜ ≤ ENNReal.ofReal ε) :
    ∃ (u : ℕ → ℝ≥0) (K : ℕ → Set LowTriple), Tendsto u atTop (𝓝 0) ∧
      (∀ i, IsCompact (K i)) ∧ ∀ n i, weightedQuarterLaw θ n (K i)ᶜ ≤ u i := by
  obtain ⟨u,_,up,lim⟩ : ∃ u : ℕ → ℝ≥0, StrictAnti u ∧ (∀ i, 0 < u i) ∧
    Tendsto u atTop (𝓝 0) := exists_seq_strictAnti_tendsto 0
  have step (i : ℕ) : ∃ K : Set LowTriple, IsCompact K ∧
      ∀ n, weightedQuarterLaw θ n Kᶜ ≤ u i := by
    obtain ⟨K,kc,later⟩ := tail (u i) (by exact_mod_cast up i)
    obtain ⟨N,hn⟩ := eventually_atTop.mp later
    have one (j : Fin N) : ∃ L : Set LowTriple, IsCompact L ∧
        (weightedQuarterLaw θ j).toMeasure Lᶜ ≤ u i := by
      obtain ⟨L,lc,small⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := (weightedQuarterLaw θ j).toMeasure))
        (u i) (ENNReal.coe_pos.mpr (up i))
      exact ⟨L,lc,small _ (mem_singleton _)⟩
    choose L lc small using one
    let A := K ∪ ⋃ j, L j
    refine ⟨A,kc.union (isCompact_iUnion lc),?_⟩
    intro n
    rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    by_cases h : N ≤ n
    · have bound := hn n h
      rw [ENNReal.ofReal_coe_nnreal] at bound
      exact (measure_mono (compl_subset_compl_of_subset (show K ⊆ A from subset_union_left))).trans bound
    let j : Fin N := ⟨n,lt_of_not_ge h⟩
    have sub : L j ⊆ A := (subset_iUnion L j).trans subset_union_right
    exact (measure_mono (compl_subset_compl_of_subset sub)).trans (small j)
  choose K kc bound using step
  exact ⟨u,K,lim,kc,fun n i => bound i n⟩

#print axioms upgrade_quarter_tightness
end KiwiLean.R007.BlockFourier.MacroBridge
