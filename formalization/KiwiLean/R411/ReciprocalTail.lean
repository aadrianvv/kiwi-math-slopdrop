import KiwiLean.R411.ReciprocalPhase

/-! # The uniform tail in the reciprocal frequency variable

The interval from the cutoff to one costs at most `1.2/n` by a constant
bound. Integrating a power on the remaining ray costs at most `1.1/n`.
-/

namespace KiwiLean.R411

open Complex MeasureTheory Set Real Filter KiwiLean.R411.Oscillation

variable {n : ℕ} {φ : ℝ → ℝ} {z t y : ℝ}

noncomputable def frequencyCut (n : ℕ) := √(1-2/(n : ℝ))

theorem frequencyCut_bounds (hn : 11 ≤ n) : 0.9 ≤ frequencyCut n ∧ frequencyCut n ≤ 1 := by
  have hn' : 11 ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : 0 < (n : ℝ) := by linarith
  have h2 : 2 / (n : ℝ) ≤ 0.19 := by rw [div_le_iff₀ h0]; linarith
  unfold frequencyCut
  constructor
  · rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  · rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one, by linarith [div_pos (by norm_num : (0 : ℝ) < 2) h0]⟩

theorem attenuation_pos (n : ℕ) (z : ℝ) (hy : 0 ≤ y) : 0 < attenuation n z y := by
  unfold attenuation
  positivity

theorem attenuation_antitone (n : ℕ) (z : ℝ) :
    AntitoneOn (attenuation n z) (Ici 0) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  unfold attenuation
  rw [mul_pow z, mul_pow z]
  gcongr

@[simp] theorem attenuation_zero (n : ℕ) (hn : 0 < n) (z : ℝ) :
    attenuation n z 0 = 1 := by
  simp [attenuation, hn.ne']

theorem reciprocalIntegrand_norm (n : ℕ) (φ : ℝ → ℝ) (z t : ℝ) (hy : 0 < y) :
    ‖reciprocalIntegrand n φ z t y‖ = attenuation n z y * (√y)⁻¹ := by
  rw [reciprocalIntegrand, norm_smul, norm_smul, Real.norm_of_nonneg
    (attenuation_pos n z hy.le).le, Real.norm_of_nonneg (by positivity : 0 ≤ (√y)⁻¹),
    wave, Complex.norm_exp_I_mul_ofReal, mul_one]

private theorem reciprocal_near (hn : 11 ≤ n) (φ : ℝ → ℝ) (z t : ℝ) :
    ‖∫ y in Ioc (frequencyCut n) 1, reciprocalIntegrand n φ z t y‖ ≤ 1.2 / n := by
  let a := frequencyCut n
  have hb : 0.9 ≤ a := (frequencyCut_bounds hn).1
  have ha : a ≤ 1 := (frequencyCut_bounds hn).2
  have h0 : 0 < a := by linarith
  have h1 : 0.9 ≤ √a := by rw [Real.le_sqrt (by norm_num) h0.le]; linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : a^2 = 1-2/(n : ℝ) := by
    apply Real.sq_sqrt
    have hh : (11 : ℝ) ≤ n := by exact_mod_cast hn
    rw [sub_nonneg, div_le_iff₀ hn']
    linarith
  have hi : IntegrableOn (fun _ => (√a)⁻¹) (Ioc a 1) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  refine (norm_integral_le_integral_norm _).trans (le_trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi ?_) ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy' := h0.trans hy.1
    rw [reciprocalIntegrand_norm n φ z t hy']
    have hle : attenuation n z y ≤ 1 := by
      rw [← attenuation_zero n (by omega) z]
      exact attenuation_antitone n z (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy'.le) hy'.le
    exact (mul_le_of_le_one_left (by positivity) hle).trans
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr h0) (Real.sqrt_le_sqrt hy.1.le)
        |>.trans_eq (one_div _) |>.trans' (one_div _).symm.le)
  · rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr ha), smul_eq_mul,
      ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr h0)]
    have hb' : (1-a) * 1.9 ≤ 2/(n : ℝ) := by
      nlinarith only [he, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    have hl := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1.2/(n : ℝ) by positivity)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at hl
    have h2 : 2/(n : ℝ) ≤ (1.2*0.9)/(n : ℝ) * 1.9 := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by norm_num) hn'.le
    rw [div_mul_eq_mul_div]
    linarith only [hb', hl, h2]

private theorem reciprocal_far (hn : 11 ≤ n) (φ : ℝ → ℝ) (z t : ℝ) :
    ‖∫ y in Ioi (1 : ℝ), reciprocalIntegrand n φ z t y‖ ≤ 1.1 / n := by
  have hn' : (11 : ℝ) ≤ n := by exact_mod_cast hn
  have he : -(n : ℝ)-1/2 < -1 := by linarith
  have hi := integrableOn_Ioi_rpow_of_lt he zero_lt_one
  refine (norm_integral_le_integral_norm _).trans (le_trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi ?_) ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0 < y := zero_lt_one.trans hy
    rw [reciprocalIntegrand_norm n φ z t hy', Real.rpow_sub hy', Real.rpow_neg hy'.le,
      Real.rpow_natCast, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold attenuation
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    have hs : y^n ≤ √(1+y^(2*n)) := by
      rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul, mul_comm n 2]
      linarith
    exact hs.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _)
      (Real.one_le_rpow (by nlinarith [sq_nonneg (z*y)]) (by norm_num)))
  · rw [integral_Ioi_rpow_of_lt he zero_lt_one, Real.one_rpow,
      show -(n : ℝ)-1/2+1 = -((n : ℝ)-1/2) by ring, neg_div_neg_eq,
      div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

theorem reciprocal_tail (hn : 11 ≤ n)
    (hi : IntegrableOn (reciprocalIntegrand n φ z t) (Ioi 0)) :
    ‖∫ y in Ioi (frequencyCut n), reciprocalIntegrand n φ z t y‖ ≤ 2.3 / n := by
  have h0 : 0 ≤ frequencyCut n := (by norm_num : (0 : ℝ) ≤ 0.9).trans (frequencyCut_bounds hn).1
  have h1 := (frequencyCut_bounds hn).2
  rw [← Ioc_union_Ioi_eq_Ioi h1, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hi.mono_set (fun _ h => lt_of_le_of_lt h0 h.1)) (hi.mono_set (Ioi_subset_Ioi zero_le_one))]
  refine (norm_add_le _ _).trans ((add_le_add (reciprocal_near hn φ z t)
    (reciprocal_far hn φ z t)).trans_eq ?_)
  rw [← add_div]
  norm_num

#print axioms reciprocal_tail

end KiwiLean.R411
