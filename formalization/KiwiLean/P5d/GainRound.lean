import KiwiLean.P5d.GridGain

/-! Round the mean gap count to a positive integer. If the count is
smaller than two in expectation, the one-point event is certain. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Real
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d m k : ℕ} {P : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

theorem BrownianMesh.gain_round (hB : BrownianMesh X P B) (m : ℕ) (g : ℝ) :
    ∃ K : ℕ, 0 < K ∧ gapMean B m g ≤ 4*K ∧
      1/4 ≤ (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real (meshGap m K g) := by
  by_cases hh : 1 ≤ gapMean B m g / 2
  · let K := ⌊gapMean B m g / 2⌋₊
    have hk : 0 < K := Nat.floor_pos.mpr hh
    have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
    have hu : gapMean B m g / 2 < (K:ℝ)+1 := Nat.lt_floor_add_one _
    exact ⟨K,hk,by linarith,hB.gap_success (Nat.floor_le (zero_le_one.trans hh))⟩
  · refine ⟨1,by decide,by push_cast; linarith,?_⟩
    have he : meshGap (d := d) m 1 g = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      have hs : ({0} : Finset ℕ) ⊆ Finset.range (m+1) :=
        Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))
      have hc : Chain (GapStep g) (extendWord z) {0} := by simp [Chain]
      exact (show 1 ≤ ({0} : Finset ℕ).card by simp).trans (le_optimum hs hc)
    rw [he,probReal_univ]
    norm_num

theorem BrownianMesh.gain_from_gap (hB : BrownianMesh X P B)
    {u : ℝ} (hk : 0 < k)
    (hr : 2*(meshLaw m B : Measure (Fin (m+2) → VectorD d)).real (endpointLarge m u) +
      ((m:ℝ)+1)*(3/4:ℝ)^(4*k) < 1/8)
    (hh : a B k ≤ 2*((4*k*k^13:ℕ):ℝ)*gapMean B m (14*u) + 1) :
    ∃ K : ℕ, 0 < K ∧ 1/16 + ((m:ℝ)+1)*(3/4:ℝ)^(4*k) < gapSurplus B m K u ∧
      a B k ≤ 33*(k:ℝ)^14*K := by
  obtain ⟨K,hK,h₁,h₂⟩ := hB.gain_round m (14*u)
  refine ⟨K,hK,?_,?_⟩
  · unfold gapSurplus
    linarith only [hr,h₂]
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
    have hp := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 14) hk') hK'
    have hm := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*(4*(k:ℝ)*k^13))
    push_cast at hh
    linarith only [hh,hp,hm]

#print axioms BrownianMesh.gain_from_gap
end
end KiwiLean.P5d
