import KiwiLean.R411.FractionalHighest
import KiwiLean.R411.KernelEnergy

/-! # Positive frequencies and reciprocity of the spectral factor -/

namespace KiwiLean.R411

open Complex MeasureTheory Set Real Filter
open scoped ComplexConjugate

variable {n : ℕ} {g : ℕ → ℝ → ℝ} {z t : ℝ}

noncomputable def fractionalSpectrum (n : ℕ) (z t v : ℝ) :=
  fractionalPhase z t v * ((I*v)^n / complexDenom n (I*v))

theorem fractionalSpectrum_integrable (hn : 0 < n) (hz : 0 < z) (t : ℝ) :
    Integrable (fractionalSpectrum n z t) := by
  refine (fractionalPhase_integrable hz t).norm.mono'
    (Measurable.aestronglyMeasurable (by
      unfold fractionalSpectrum fractionalPhase fractionalMultiplier complexDenom
      fun_prop)) ?_
  filter_upwards with v
  rw [fractionalSpectrum, norm_mul, norm_div, norm_pow, norm_mul, norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one
    (zero_lt_one.trans_le (complexDenom_norm_ge hn v).1)).mpr
    (complexDenom_norm_ge hn v).2)

theorem fractionalSpectrum_neg (n : ℕ) (hz : 0 < z) (t v : ℝ) :
    fractionalSpectrum n z t (-v) = conj (fractionalSpectrum n z t v) := by
  have ha : ((z : ℂ) - I*v).arg ≠ π :=
    Complex.slitPlane_arg_ne_pi (Or.inl (by simpa using hz))
  have hm : fractionalMultiplier z (-v) = conj (fractionalMultiplier z v) := by
    simpa [fractionalMultiplier, map_ofNat] using
      Complex.conj_cpow ((z : ℂ) - I*v) (-(3/2) : ℂ) ha
  simp [fractionalSpectrum, fractionalPhase, hm, ← Complex.exp_conj, complexDenom]

theorem FundamentalSolution.fractional_positive (hg : FundamentalSolution n g)
    (hz : 0 < z) (ht : 0 ≤ t) :
    |fractionalTest g n z t| ≤ (1/π) * ‖∫ v in Ioi (0 : ℝ), fractionalSpectrum n z t v‖ := by
  have hi := fractionalSpectrum_integrable hg.pos hz t
  have he : (∫ v in Iic (0 : ℝ), fractionalSpectrum n z t v) =
      conj (∫ v in Ioi (0 : ℝ), fractionalSpectrum n z t v) := by
    have hh := integral_comp_neg_Ioi 0 (fractionalSpectrum n z t)
    simp_rw [fractionalSpectrum_neg n hz, neg_zero] at hh
    exact hh.symm.trans integral_conj
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hg.fractional_high hz ht, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  change (2*π)⁻¹ * ‖∫ v, fractionalSpectrum n z t v‖ ≤ _
  rw [← integral_add_compl measurableSet_Ioi hi, compl_Ioi, he]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ (2*π)⁻¹)).trans_eq ?_
  rw [RCLike.norm_conj]
  field_simp
  ring

theorem complexDenom_reciprocal (hn : 0 < n) {w : ℂ} (hw : w ≠ 0) :
    complexDenom n w = w^n * complexDenom n w⁻¹ := by
  unfold complexDenom
  rw [Finset.mul_sum]
  conv_lhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, coeff_reflect hn hj', pow_sub₀ _ hw hj', inv_pow]
  ring

theorem spectral_reciprocal (hn : 0 < n) {y : ℝ} (hy : 0 < y) :
    (I*(y⁻¹ : ℝ))^n / complexDenom n (I*(y⁻¹ : ℝ)) =
      (conj (complexDenom n (I*y)))⁻¹ := by
  have hw : I*(y⁻¹ : ℝ) ≠ 0 := mul_ne_zero I_ne_zero
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero hy.ne'))
  have he : complexDenom n (I*(y⁻¹ : ℝ))⁻¹ = conj (complexDenom n (I*y)) := by
    simp [complexDenom, mul_comm, Complex.inv_I]
  rw [complexDenom_reciprocal hn hw, he, ← div_div, div_self (pow_ne_zero _ hw), one_div]

#print axioms FundamentalSolution.fractional_positive
#print axioms spectral_reciprocal

end KiwiLean.R411
