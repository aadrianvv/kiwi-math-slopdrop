import KiwiLean.S0005.CutVisit

/-! # Two-sided escape bounds at one scale

R is a squared radius. The path starts the observation window at a
distance between two and four times the radius. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Real Set
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → ℂ}
  [IsProbabilityMeasure μ] {s R T : ℝ} {A B : Set Ω}

private theorem gap (hs : s ∈ Icc (0:ℝ) 1) (hr : 0 < R) (hr' : R ≤ 1) :
    1/20 ≤ log (99/R) - 3/5 - log ((100-s+2*R)/(R+2*R)) := by
  have pos : 0 < 100-s+2*R := by linarith [hs.2]
  have z : 20/7 ≤ 99/R / ((100-s+2*R)/(R+2*R)) := by
    field_simp
    rw [le_div_iff₀ (by linarith : 0 < 100-s+R*2)]
    linarith [hs.1]
  have m := (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 20/7)).trans
    (Real.log_le_log (by norm_num) z)
  rw [Real.log_div (by positivity) (by positivity)] at m
  linarith

theorem escape_lower (h : Brownian μ W) (hs : s ∈ Icc (0:ℝ) 1)
    (hr : 0 < R) (hr' : R ≤ 1) (p : Past W s A)
    {S : Set ℝ} (hc : S.Countable) (sub : S ⊆ Icc s 1)
    (start : ∀ ω ∈ A, 4*R ≤ ‖W s ω‖^2) :
    μ.real A * (1/20) ≤ μ.real (A ∩ away W (6/5*R) S) * (100+log (1/R)) := by
  have x : log (99/R) - 3/5 ≤ log ((100-1)/R) - 6/5*R/(2*R) := by
    rw [show (100:ℝ)-1 = 99 by norm_num, show 6/5*R/(2*R) = 3/5 by field_simp; ring]
  have y : log (99/R) - 3/5 ≤ 100 + log (1/R) := by
    rw [Real.log_div (by norm_num) hr.ne',one_div,log_inv]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 99)]
  exact (mul_le_mul_of_nonneg_left (gap hs hr hr') measureReal_nonneg).trans
    ((escape_bound h hr (by linarith) hs le_rfl p hc sub x (by positivity : 0 ≤ 2*R)
      (fun ω hw => by linarith [start ω hw])).trans
        (mul_le_mul_of_nonneg_left y measureReal_nonneg))

theorem escape_upper (h : Brownian μ W) (hs : 0 ≤ s) (hst : 2*s ≤ T) (ht : T ≤ 1)
    (hr : 0 < R) (p : Past W s A) (sub : B ⊆ A)
    (start : ∀ ω ∈ A, ‖W s ω‖^2 ≤ 16*R)
    (safe : ∀ ω ∈ B, ∀ u ∈ Icc s T, R ≤ ‖W u ω‖^2) :
    μ.real B * (log (T/R) - 1) ≤ μ.real A * 386 := by
  rcases le_total (log (T/R) - 1) 0 with l | l
  · exact (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg l).trans (by positivity)
  have tp : 0 < T := by
    rcases (show 0 ≤ T by linarith).eq_or_lt with he | he
    · rw [← he,zero_div,log_zero] at l
      linarith
    exact he
  have ll : log (T/R) - 1 ≤ log (T/(R/48)) - 1 := by
    gcongr; linarith
  rw [show (386:ℝ) = 2+384 by norm_num]
  exact avoid_upper h (by positivity) hs hst ht l ll p sub
    (fun ω hw => by linarith [start ω hw]) (fun ω hw u hu => by linarith [safe ω hw u hu])

#print axioms escape_lower
#print axioms escape_upper
end KiwiLean.S0005.Cut
