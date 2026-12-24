import KiwiLean.R411.FractionalInversion

/-! # The uniform highest-derivative estimate in the fractional test

The first estimate integrates the multiplier alone. The second uses its
supremum together with the integral of the inverse spectral factor.
-/

namespace KiwiLean.R411

open Complex MeasureTheory Set Real Filter

variable {n : ℕ} {g : ℕ → ℝ → ℝ} {z t : ℝ}

theorem inv_complexDenom_integral (hn : 1 < n) :
    Integrable (fun v : ℝ => ‖complexDenom n (I*v)‖⁻¹) ∧
    (∫ v : ℝ, ‖complexDenom n (I*v)‖⁻¹) ≤ 2*n/(n-1 : ℝ) := by
  have hn' : 0 < n := by omega
  have hn'' : 1 < (n : ℝ) := by exact_mod_cast hn
  let f := fun v : ℝ => ‖complexDenom n (I*v)‖⁻¹
  have hm : Measurable f := by unfold f complexDenom; fun_prop
  have h0 (v : ℝ) : f v ≤ 1 := inv_le_one_of_one_le₀ (complexDenom_norm_ge hn' v).1
  have ht (v : ℝ) (hv : 1 < |v|) : f v ≤ |v| ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg (abs_nonneg _), Real.rpow_natCast]
    exact one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans hv) _) (complexDenom_norm_ge hn' v).2
      |>.trans_eq (one_div _)
      |>.trans' (one_div _).symm.le
  obtain ⟨hi, he⟩ := power_tail_estimate hm (fun v => by unfold f; positivity)
    zero_lt_one (neg_lt_neg hn'') h0 ht
  refine ⟨hi, he.trans (le_of_eq ?_)⟩
  rw [Real.one_rpow, show -(n : ℝ)+1 = -((n : ℝ)-1) by ring]
  field_simp
  ring

/-- The factor `G` in (18). -/
noncomputable def fractionalG (n : ℕ) (z : ℝ) :=
  min (1 / √z) (n / (π * (n-1) * z^(3/2 : ℝ)))

theorem FundamentalSolution.fractional_low_bound (hg : FundamentalSolution n g)
    (hn : 1 < n) (hz : 0 < z) (ht : 0 ≤ t) :
    |∫ y in Ioi (0 : ℝ), fractionalWeight z y * g 0 (t+y)| ≤ fractionalG n z := by
  let f := fun v : ℝ => fractionalPhase z t v / complexDenom n (I*v)
  have he (v : ℝ) : ‖f v‖ = ‖fractionalMultiplier z v‖ * ‖complexDenom n (I*v)‖⁻¹ := by
    rw [show f v = _ from rfl, norm_div, fractionalPhase_norm, div_eq_mul_inv]
  have hi : (∫ v, ‖f v‖) ≤ 2 * π / √z := by
    apply le_trans _ (fractionalMultiplier_integrable hz).2
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (fractionalMultiplier_integrable hz).1.norm
    filter_upwards with v
    rw [he]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (inv_le_one_of_one_le₀ (complexDenom_norm_ge hg.pos v).1)
  have hj : (∫ v, ‖f v‖) ≤ z ^ (-(3/2) : ℝ) * (2*n/((n : ℝ)-1)) := by
    have hu := inv_complexDenom_integral hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu.2 (by positivity : 0 ≤ z ^ (-(3/2) : ℝ)))
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hu.1.const_mul _)
    filter_upwards with v
    rw [he]
    exact mul_le_mul_of_nonneg_right (fractionalMultiplier_bound hz v) (by positivity)
  have hpi := Real.pi_pos
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hg.fractional_low hz ht, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm f)
    (by positivity : 0 ≤ (2*π)⁻¹)) ?_
  apply le_min
  · refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (2*π)⁻¹)).trans_eq ?_
    field_simp
  · refine (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (2*π)⁻¹)).trans_eq ?_
    rw [Real.rpow_neg hz.le]
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    field_simp

theorem fractionalTest_highest {c : Fin n → ℂ} (hn : 1 < n)
    (hg : FundamentalSolution n (expFamily (fun i => stableRoot n i.val) c))
    (hz : 0 < z) (ht : 0 ≤ t) :
    |iteratedDeriv n (fractionalTest (expFamily (fun i => stableRoot n i.val) c) n z) t| ≤
      fractionalG n z := by
  have hr (i : Fin n) : (stableRoot n i.val).re < 0 := stableRoot_re_neg i.isLt
  have hp := expFamily_period hg.pos (fractionalCoeff (fun i => stableRoot n i.val) c z) 0 t
  rw [zero_add, two_mul] at hp
  rw [fractionalTest_deriv hr hz, hp, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    fractionalCoeff_integral hr hz]
  exact hg.fractional_low_bound hn hz ht

#print axioms fractionalTest_highest

end KiwiLean.R411
