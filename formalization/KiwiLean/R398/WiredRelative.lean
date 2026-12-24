import KiwiLean.R398.WiredPower

/-!
# Making both conditional comparisons relative

The rough annular bound loses a factor 1/x. A two-power bound on
coupling failure thus still gives a relative O(x) error.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set Real
noncomputable section

theorem relative_error {a b d : ℝ} (bp : 0 < b) (h : |a-b| ≤ d*b) : |a/b-1| ≤ d := by
  rw [← div_self bp.ne',← sub_div,abs_div,abs_of_pos bp]
  exact (div_le_iff₀ bp).mpr h

theorem test_lower {h : ℝ → ℝ} {U : Set Site} {ℓ k e : ℝ}
    (lp : 1 ≤ ℓ) (kp : 0 < k) (tiny : e ≤ 1/2)
    (test : |testMass h U ℓ / (k * ℓ ^ armExponent) - 1| ≤ e) :
    k * ℓ ^ armExponent / 2 ≤ testMass h U ℓ := by
  have pos := mul_pos kp (rpow_pos_of_pos (zero_lt_one.trans_le lp) armExponent)
  have bound : 1/2 ≤ testMass h U ℓ / (k * ℓ ^ armExponent) := by
    linarith only [(abs_le.mp test).1,tiny]
  linarith only [(le_div_iff₀ pos).mp bound]

theorem test_factor (h : ℝ → ℝ) {U : Set Site} {ℓ : ℝ}
    (u : Domain U) (lp : 1 ≤ ℓ) : testMass h U ℓ =
      (radius U ^ armExponent * reachProb U ℓ) * condSmooth h U ℓ := by
  unfold testMass condSmooth
  rw [mul_assoc,mul_div_cancel₀ _ (reachProb_pos u lp).ne']

theorem test_positive {h : ℝ → ℝ} {U : Set Site} {ℓ k e : ℝ}
    (u : Domain U) (rp : 0 < radius U) (lp : 1 ≤ ℓ) (kp : 0 < k) (tiny : e ≤ 1/2)
    (test : |testMass h U ℓ / (k * ℓ ^ armExponent) - 1| ≤ e) :
    0 < testMass h U ℓ ∧ 0 < condSmooth h U ℓ := by
  have pos := mul_pos kp (rpow_pos_of_pos (zero_lt_one.trans_le lp) armExponent)
  have m := (half_pos pos).trans_le (test_lower lp kp tiny test)
  refine ⟨m,?_⟩
  rw [test_factor h u lp] at m
  exact pos_of_mul_pos_right m (mul_pos (rpow_pos_of_pos rp _) (reachProb_pos u lp)).le

theorem condSmooth_lower {h : ℝ → ℝ} {U : Set Site} {ℓ k K x : ℝ}
    (u : Domain U) (rp : 0 < radius U) (lp : 1 ≤ ℓ) (kp : 0 < k)
    (xp : 0 < x) (tiny : K * x ≤ 1/2)
    (test : |testMass h U ℓ / (k * ℓ ^ armExponent) - 1| ≤ K * x)
    (rough : radius U ^ armExponent * reachProb U ℓ * x ≤ K * ℓ ^ armExponent) :
    k * x ≤ 2 * K * condSmooth h U ℓ := by
  have low := test_lower lp kp tiny test
  rw [test_factor h u lp] at low
  have pos := (test_positive u rp lp kp tiny test).2
  have e := mul_le_mul_of_nonneg_right rough pos.le
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos (zero_lt_one.trans_le lp) armExponent)
  linarith only [e,mul_le_mul_of_nonneg_right low xp.le]

namespace WiredAt

variable {h : ℝ → ℝ} {U V : Set Site} {ℓ k K x : ℝ}
    (data : WiredAt h k K ℓ x U V)

include data in
theorem arm_ratio (u : Domain U) (v : Domain V) (Kp : 0 < K) (xp : 0 < x) (small : x ≤ 1) :
    |condArm U ℓ / condArm V ℓ - 1| ≤ K^2 * x := by
  obtain ⟨pair,fail⟩ := data.coupling
  have p := condArm_pos v data.large
  apply relative_error p
  refine (pair.compare_arm u v data.large data.inner_left data.inner_right).trans ?_
  have step := mul_le_mul fail data.attach (by exact MeasureTheory.measureReal_nonneg) (by positivity)
  refine step.trans ?_
  have xx : x^2 ≤ x := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right xx (mul_pos (sq_pos_of_pos Kp) p).le]

include data in
theorem smooth_ratio (win : Window h) (u : Domain U) (v : Domain V) (rv : 0 < radius V)
    (kp : 0 < k) (Kp : 0 < K) (xp : 0 < x) (tiny : K*x ≤ 1/2) :
    |condSmooth h U ℓ / condSmooth h V ℓ - 1| ≤ (2*K^2/k)*x := by
  obtain ⟨pair,fail⟩ := data.coupling
  have p := (test_positive v rv data.large kp tiny data.test_right).2
  apply relative_error p
  refine ((pair.compare_smooth win u v data.large).trans fail).trans ?_
  have bound := condSmooth_lower v rv data.large kp xp tiny data.test_right data.rough
  apply le_of_mul_le_mul_left _ kp
  field_simp
  linarith only [bound]

end WiredAt

end
end KiwiLean.R398.Arm
