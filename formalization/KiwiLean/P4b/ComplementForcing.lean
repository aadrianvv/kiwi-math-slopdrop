import KiwiLean.P4b.LampertiCovariance

/-! A positive right-hand side for the complementary covariance gap. -/
namespace KiwiLean.P4b
open Real Set
noncomputable section

def lead (a : ℝ) : ℝ := a*(1-2*a)/(2+4*a)
theorem lead_pos {a : ℝ} (ha : 0 < a) (ha' : a < 1/2) : 0 < lead a := by
  unfold lead
  have hh : 0 < 1-2*a := by linarith
  positivity

private theorem coarse {a t : ℝ} (ha : 0 < a) (ha' : a < 1/2) (ht : 0 < t) :
    forcing a t ≤ coeff a*(2-2*a)*mode (-a) t + a*(1+a)*mode (-(1-a)) t := by
  have hh := powerRemainder_sign (y := mode (-1) t) (p := 2*a) (by linarith) (by linarith)
    ⟨(mode_pos (-1) t).le, mode_lt_one ht⟩
  have h : powerRemainder (2*a) (mode (-1) t) ≤ 0 := by
    by_contra! h
    exact (not_lt.mpr hh) (mul_neg_of_neg_of_pos (by linarith) h)
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by unfold coeff; positivity) (mode_pos _ _).le) h)

private theorem fine {b t : ℝ} (hb : 1/2 < b) (hb' : b < 1) (ht : 0 < t) :
    coeff b*(2-2*b)*mode (-b) t + b*(1+b)*mode (-(1-b)) t ≤ forcing b t := by
  have hb₀ : 0 < b := by linarith
  have hh := powerRemainder_sign (y := mode (-1) t) (p := 2*b) (by linarith) (by linarith)
    ⟨(mode_pos (-1) t).le, mode_lt_one ht⟩
  have h := nonneg_of_mul_nonneg_right hh (show 0 < 2*b-1 by linarith)
  exact le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by unfold coeff; positivity) (mode_pos _ _).le) h)

theorem forcing_compare {a t : ℝ} (ha : 0 < a) (ha' : a < 1/2) (ht : 0 < t) :
    lead a * ((2-2*a)*mode (-a) t + (2*a-1)*mode (-(1+a)) t)
      ≤ forcing (1-a) t - forcing a t := by
  have h := fine (b := 1-a) (by linarith) (by linarith) ht
  rw [sub_sub_cancel] at h
  have hb : 0 < 1-a := by linarith
  have h₁ : (1-a)*(1+(1-a)) - coeff a*(2-2*a) = lead a * (2-2*a) := by
    unfold lead coeff
    field_simp
    ring
  have h₂ : coeff (1-a)*(2-2*(1-a)) - a*(1+a) = a*(1-a)*(1-2*a)/(1+2*(1-a)) := by
    unfold coeff
    field_simp
    ring
  have h' : 0 ≤ a*(1-a)*(1-2*a)/(1+2*(1-a)) := by
    have := show 0 < 1-2*a by linarith
    positivity
  have hx := mul_nonneg (h'.trans h₂.ge) (mode_pos (-(1-a)) t).le
  have hy := mul_nonpos_of_nonneg_of_nonpos (lead_pos ha ha').le
    (mul_nonpos_of_nonpos_of_nonneg (show 2*a-1 ≤ 0 by linarith) (mode_pos (-(1+a)) t).le)
  linarith only [hx, hy, h, coarse ha ha' ht, congrArg (· * mode (-a) t) h₁]

/-- Elementary quantitative lower bound, including the origin. -/
theorem shape_lower {t : ℝ} (ht : 0 ≤ t) :
    min (t^2) 1 / 5 ≤ 1 - (1+t)*exp (-t) := by
  have he := quadratic_le_exp_of_nonneg ht
  have h₀ : 0 ≤ 1 - min (t^2) 1 / 5 := by linarith [min_le_right (t^2) (1:ℝ)]
  have hh : 1+t ≤ (1-min (t^2) 1/5)*(1+t+t^2/2) := by
    rcases le_total t 1 with h | h
    · have hq : t^2 ≤ 1 := by nlinarith
      rw [min_eq_left hq]
      have hp := mul_le_mul_of_nonneg_left (show 1+t+t^2/2 ≤ 5/2 by linarith) (sq_nonneg t)
      linarith
    have hq : 1 ≤ t^2 := by nlinarith
    rw [min_eq_right hq]
    nlinarith
  rw [exp_neg, ← div_eq_mul_inv]
  exact le_sub_comm.mpr ((div_le_iff₀ (exp_pos _)).mpr (hh.trans (mul_le_mul_of_nonneg_left he h₀)))

#print axioms forcing_compare
#print axioms shape_lower
end
end KiwiLean.P4b
