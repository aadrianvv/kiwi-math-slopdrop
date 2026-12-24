import PolynomialCircleBound
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

theorem characteristic_norm_le_geometric (A : Set ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖evalAbsSeries (characteristicSeries A) z‖ ≤ (1-‖z‖)⁻¹ := by
  have hp (n : ℕ) : ‖evalTerm (characteristicSeries A) z n‖ ≤ ‖z‖^n := by
    change ‖indicatorScalar A n * z^n‖ ≤ _
    rw [norm_mul,norm_pow]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (indicatorScalar_norm_le A n) (pow_nonneg (norm_nonneg _) _)
  have he := summable_geometric_of_lt_one (norm_nonneg z) hz
  have H := he.of_nonneg_of_le (fun _ => norm_nonneg _) hp
  unfold evalAbsSeries
  refine (norm_tsum_le_tsum_norm H).trans ?_
  rw [← tsum_geometric_of_lt_one (norm_nonneg z) hz]
  exact H.tsum_le_tsum hp he

/-- After zero removal, the characteristic quotient grows at most
polynomially in the inverse radial distance to the unit circle. -/
theorem characteristic_quotient_upper (A : Set ℕ) (U : ℂ[X]) (hU : U ≠ 0) (H : ℂ → ℂ)
    (hH : ∀ z, ‖z‖ < 1 → evalAbsSeries (characteristicSeries A) z = U.eval z * H z) :
    ∃ r : ℝ, 0 ≤ r ∧ r<1 ∧ ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖<1 →
      ‖H z‖ ≤ (‖U.leadingCoeff‖)⁻¹ * ((1-‖z‖)⁻¹)^(U.natDegree+1) := by
  obtain ⟨r,hr0,hr1,hr⟩ := polynomial_radial_lower U
  refine ⟨r,hr0,hr1,?_⟩
  intro z hzr hz
  have hpos : 0 < 1-‖z‖ := sub_pos.mpr hz
  have hlc : 0 < ‖U.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hU)
  have hg := characteristic_norm_le_geometric A hz
  rw [hH z hz,norm_mul] at hg
  have hs : (‖U.leadingCoeff‖*(1-‖z‖)^U.natDegree)*‖H z‖ ≤ (1-‖z‖)⁻¹ :=
    (mul_le_mul_of_nonneg_right (hr z hzr hz) (norm_nonneg _)).trans hg
  have hp : 0 < ‖U.leadingCoeff‖*(1-‖z‖)^U.natDegree := mul_pos hlc (pow_pos hpos _)
  have he := (le_div_iff₀' hp).mpr hs
  rw [div_eq_mul_inv,mul_inv,← inv_pow] at he
  rw [pow_succ]
  calc
    ‖H z‖ ≤ (1-‖z‖)⁻¹ * (‖U.leadingCoeff‖⁻¹ * ((1-‖z‖)⁻¹)^U.natDegree) := he
    _ = _ := by ring

#print axioms characteristic_quotient_upper
end KiwiLean.P3a
