import KiwiLean.P9a.TotalCosts

/-! The sharper, quasipolynomial dependence on the dimension in the
total-count estimate. This is separate from the Helly conversion. -/
namespace KiwiLean.P9a
open _root_.KiwiLean.P9a.Geometry
noncomputable section

private def profile (d : ℕ) := Real.exp (96 * Real.log (2*(d:ℝ))^2)

private theorem payment {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d)
    {b fee : ℝ} (hb : 0 ≤ b) (hf : fee ≤ (2*(d:ℝ))^b)
    (ht : b/96 ≤ 1 - (m:ℝ)/d) :
    profile m * fee ≤ profile d := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hd : (1:ℝ) ≤ d := by exact_mod_cast hm.trans hmd
  have hh := Real.log_le_sub_one_of_pos (show 0 < (2*(m:ℝ))/(2*d) by positivity)
  rw [Real.log_div (by positivity) (by positivity),
    show (2*(m:ℝ))/(2*d) = (m:ℝ)/d by field_simp] at hh
  have hg : b/96 ≤ Real.log (2*(d:ℝ)) - Real.log (2*(m:ℝ)) := by linarith
  have he := Real.log_nonneg (show 1 ≤ 2*(m:ℝ) by linarith)
  have he' := Real.log_nonneg (show 1 ≤ 2*(d:ℝ) by linarith)
  have hl := mul_le_mul hg
    (le_add_of_nonneg_right he : Real.log (2*(d:ℝ)) ≤ _ + Real.log (2*(m:ℝ)))
    he' ((show 0 ≤ b/96 by positivity).trans hg)
  unfold profile
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.exp_le_exp]
  linarith only [hl]

private theorem thin_payment {d : ℕ} (hd : 2 ≤ d) :
    profile (d-1) * thinFee d ≤ profile d := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine payment (by omega) (by omega) (b := 12/(d:ℝ)) (by positivity) ?_ ?_
  · have hh : 16*(d:ℝ)^6+1 ≤ (2*(d:ℝ))^6 := by
      rw [mul_pow]
      linarith [one_le_pow₀ h (n := 6)]
    refine (Real.rpow_le_rpow (by positivity) hh (show 0 ≤ 2/(d:ℝ) by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    rw [show ((6:ℕ):ℝ) * (2/(d:ℝ)) = 12/(d:ℝ) by norm_num; ring]
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  field_simp; linarith

private theorem bulk_32 {d : ℕ} (hd : 1 ≤ d) :
    bulkFee d ≤ (2*(d:ℝ))^(32:ℝ) := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : Frame.layerCost d ≤ 33*(d:ℝ)^3 := by
    unfold Frame.layerCost
    linarith [one_le_pow₀ h (n := 3)]
  have h₂ : 1+2/saving d ≤ 17*(d:ℝ)^3 := by
    have hh := pow_le_pow_left₀ (by positivity)
      (show (d:ℝ)+1 ≤ 2*d by linarith) 3
    unfold saving
    rw [div_div_eq_mul_div, div_one]
    nlinarith only [hh, one_le_pow₀ h (n := 3)]
  have h₃ := Real.exp_one_lt_three.le
  have h₄ : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hl : 0 ≤ Frame.layerCost d := by unfold Frame.layerCost; positivity
  have hs : 0 ≤ 1 + 2/saving d := by unfold saving; positivity
  unfold bulkFee Frame.scaleCost
  calc
    _ ≤ widthCost d ^ 2 *
        (3 * 3 * (2 * 9) * (33*(d:ℝ)^3) * ((d:ℝ)^2/capRadius d)^2) *
        (17*(d:ℝ)^3) := by gcongr
    _ = 1680953472 * (d:ℝ)^22 := by
      unfold widthCost capRadius
      rw [div_div_eq_mul_div, div_one]
      ring
    _ ≤ 2^32 * (d:ℝ)^32 := mul_le_mul (by norm_num)
      (pow_le_pow_right₀ h (by norm_num)) (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow, ← Real.rpow_natCast, Nat.cast_ofNat]

/-- The subexponential Andrews-type estimate with the total number of
lattice points and a uniform dimension dependence, including dimension one. -/
theorem quasipolynomial_total (d : ℕ) (hd : 1 ≤ d) :
    TotalBound d (Real.exp (96 * Real.log (2*(d:ℝ))^2)) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = 1
    · subst d
      have hh : (2:ℝ) ≤ profile 1 := by
        unfold profile
        rw [Nat.cast_one, mul_one]
        exact ((show (2:ℝ) ≤ 1 + 1 by norm_num).trans (Real.add_one_le_exp _)).trans
          (Real.exp_le_exp.mpr (by nlinarith [Real.log_two_gt_d9]))
      intro P
      exact (line_total P).trans (mul_le_mul_of_nonneg_right hh (by positivity))
    let m := (d+1)/2
    have hm : 1 ≤ m := by unfold m; omega
    have hj : m < d := by unfold m; omega
    refine total_step (by omega) hm hj (by unfold m; omega)
      (by positivity) (ih (d-1) (by omega) (by omega))
      (by positivity) (ih m hj hm) (thin_payment (by omega)) ?_
    have hmd : (m:ℝ) / d ≤ 2/3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show m*3 ≤ 2*d by unfold m; omega)
    exact payment hm hj.le (by norm_num) (bulk_32 hd) (by linarith)

#print axioms quasipolynomial_total
end
end KiwiLean.P9a
