import KiwiLean.P5a.DualTime

/-! Uniformity as the skeleton radius grows with the horizon. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter Finset
noncomputable section

variable {π : Measure Proposal} [IsProbabilityMeasure π]

theorem uniform_clock (hp : ∀ᵐ p ∂π, live p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ N : ℕ,
      Integrable (fun ω ↦ (time R N ω : ℝ)) (source π) ∧
      (∫ ω, (time R N ω : ℝ) ∂source π) ≤ C * R^2 * ((N:ℝ)+1) := by
  obtain ⟨M,hm⟩ := positive_charge hp
  refine ⟨(1+M^2) / (∫ p, charge M p ∂π), by positivity, fun R hR N ↦ ?_⟩
  have hr := zero_lt_one.trans_le hR
  obtain ⟨_,_,hclock⟩ := clock hp hr
  refine ⟨(hclock N).1,?_⟩
  obtain ⟨_,_,h⟩ := duration_linear hp hr
  let F (i : ℕ) := (pending R N i).indicator (fun _ ↦ (1:ℝ))
  have hi (i) : Integrable (F i) (source π) :=
    (integrable_const _).indicator (measurable_active (path_meas R N i))
  have he (i) : (∫ ω, F i ω ∂source π) = (source π).real (pending R N i) :=
    integral_indicator_one (measurable_active (path_meas R N i))
  have hn (i) : 0 ≤ (source π).real (pending R N i) := measureReal_nonneg
  have hsum := summable_of_sum_range_le hn (h N)
  have hs : Summable (fun i ↦ ∫ ω, ‖F i ω‖ ∂source π) := by
    refine hsum.congr (fun i ↦ ?_)
    rw [← he i]
    apply integral_congr_ae
    filter_upwards with ω
    exact (Real.norm_of_nonneg (by
      by_cases hw : ω ∈ pending R N i <;> simp [F,hw] : 0 ≤ F i ω)).symm
  have eq : (∫ ω, (time R N ω : ℝ) ∂source π) =
      ∑' i : ℕ, (source π).real (pending R N i) :=
    (integral_congr_ae (time_ae hp hr N)).trans
      ((integral_tsum_of_summable_integral_norm hi hs).symm.trans (tsum_congr he))
  rw [eq]
  refine Real.tsum_le_of_sum_range_le hn fun n ↦ ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm]
  have h₁ : M^2 ≤ M^2 * R^2 := le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hR)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) N)
  linarith only [duration hp hr M N n,h₁,h₂,sq_nonneg R]

#print axioms uniform_clock
end
end KiwiLean.P5a.Crossing.Dual
