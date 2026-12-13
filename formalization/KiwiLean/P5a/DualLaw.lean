import KiwiLean.P5a.DualPayout
import KiwiLean.P5a.DualSingle

/-! Exact iid observation law on the actual coupled sample space. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter Finset
noncomputable section

variable {π : Measure Proposal} [IsProbabilityMeasure π] {R : ℝ}

theorem output_rect (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (N : ℕ)
    (s : Finset ℕ) {T : ℕ → Set ℝ} (ht : ∀ i, MeasurableSet (T i)) :
    (source π).real (output R N ⁻¹' Set.pi (s : Set ℕ) T) =
      ∏ j ∈ s, (singleLaw π).real (T j) := by
  let K := s.sup id + 1
  have hK : s ⊆ range K := fun j hj ↦ mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f := id) hj))
  let C := cylinder hp ht hK
  have hf (j : ℕ) (hj : K ≤ j) (z : ℝ) : C.f j z = 1 := by
    have hs : j ∉ s := fun h ↦ not_lt.mpr hj (mem_range.mp (hK h))
    simp [C,cylinder,testSet,hs]
  have htail (j : ℕ) (hj : K ≤ j) : C.tail j = 1 := by
    simp [C,cylinder,Ico_eq_empty_of_le hj]
  have hh := C.payout hp hr N K hf htail
  have he : C.tail 0 = ∏ j ∈ s, (singleLaw π).real (T j) := by
    change (∏ j ∈ Ico 0 K, (singleLaw π).real (testSet s T j)) = _
    rw [← range_eq_Ico]
    refine Eq.trans (prod_subset (f := fun j ↦ (singleLaw π).real (testSet s T j)) hK ?_).symm ?_
    · intro j _ hj
      simp [testSet,hj]
    · refine prod_congr rfl fun j hj ↦ ?_
      simp [testSet,hj]
  have hm : MeasurableSet (Set.pi (s : Set ℕ) T) :=
    MeasurableSet.pi (countable_toSet s) (fun j _ ↦ ht j)
  rw [← he,← hh,← integral_indicator_one (hm.preimage (output_meas R N))]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hw : output R N ω ∈ Set.pi (s : Set ℕ) T
  · rw [Set.indicator_of_mem (show ω ∈ output R N ⁻¹' Set.pi (s : Set ℕ) T from hw)]
    symm
    refine prod_eq_one fun j _ ↦ ?_
    have hj : output R N ω j ∈ testSet s T j := by
      by_cases h : j ∈ s
      · simpa [testSet,h] using hw j h
      · simp [testSet,h]
    exact Set.indicator_of_mem hj (fun _ ↦ (1:ℝ))
  · rw [Set.indicator_of_notMem (show ω ∉ output R N ⁻¹' Set.pi (s : Set ℕ) T from hw)]
    symm
    have hn : ∃ j ∈ s, output R N ω j ∉ T j := by
      by_contra! h
      exact hw (fun j hj ↦ h j hj)
    obtain ⟨j,hj,hno⟩ := hn
    refine prod_eq_zero (hK hj) ?_
    simp [C,cylinder,testSet,hj,hno]

theorem output_law (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (N : ℕ) :
    (source π).map (output R N) = Measure.infinitePi (fun _ : ℕ ↦ singleLaw π) := by
  refine Measure.eq_infinitePi _ fun s T ht ↦ ?_
  have hm : MeasurableSet (Set.pi (s : Set ℕ) T) :=
    MeasurableSet.pi (countable_toSet s) (fun j _ ↦ ht j)
  rw [Measure.map_apply (output_meas R N) hm]
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.prod_ne_top (fun _ _ ↦ measure_ne_top _ _))).mp ?_
  rw [ENNReal.toReal_prod]
  exact output_rect hp hr N s ht

#print axioms output_law
end
end KiwiLean.P5a.Crossing.Dual
