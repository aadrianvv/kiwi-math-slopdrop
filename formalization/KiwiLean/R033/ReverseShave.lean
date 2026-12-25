import KiwiLean.R033.RadialShave
import KiwiLean.R033.ReverseCommonClock

/-! A small radial tightening of the full path suffices for the
far-side part of a good reversed suffix. Both halves may depend on the
same underlying outcome. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real

theorem reverse_suffix_of_shave {D δ J s hi : ℝ} (dp : 0 ≤ D) (jp : 0 ≤ J)
    (margin : (D+1)*exp (-(1/4:ℝ)*J) ≤ δ) (f y x : ℝ → ℝ)
    (low : ∀ t, s ≤ t → |y t| ≤ D*exp (-(t-s)/2))
    (high : ∀ t, t ≤ s → |x t| ≤ D*exp (-2*(s-t)))
    (shave : ∀ t, t ≤ s → y t + x t ≤ radialShave s (1/4) δ f t) :
    goodReverseSuffix s hi J D (1/2) f y := by
  have tight (t) (ht : t ≤ s) : y t ≤ radialShave s (1/4) δ f t + D*exp (-2*(s-t)) := by
    linarith only [shave t ht,(neg_le_abs _).trans (high t ht)]
  have pos : 0 ≤ δ := (mul_nonneg (by positivity) (exp_pos _).le).trans margin
  refine ⟨?_,?_,?_⟩
  · intro t h
    rw [abs_of_nonneg (sub_nonneg.mpr h.1),show -(1/2:ℝ)*(t-s) = -(t-s)/2 by ring]
    exact low t h.1
  · intro t h
    apply (tight t h.2).trans
    apply add_le_add
    · exact sub_le_self _ (mul_nonneg pos (exp_pos _).le)
    · apply mul_le_of_le_one_right dp
      exact exp_le_one_iff.mpr (by linarith only [h.2])
  · intro t ht
    have ts := ht.trans (sub_le_self _ jp)
    have far : J ≤ |t-s| := by
      rw [abs_of_nonpos (sub_nonpos.mpr ts)]
      linarith only [ht]
    have w := far_shave_dominates (by norm_num : (0:ℝ)<1/4)
      (by positivity : 0 ≤ D+1) margin far f
    rw [abs_of_nonpos (sub_nonpos.mpr ts),show -(2*(1/4:ℝ)) * -(t-s) = (t-s)/2 by ring] at w
    have cost := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (show -2*(s-t) ≤ (t-s)/2 by linarith only [ts])) dp
    linarith only [tight t ts,w,cost]

theorem reverse_shave_width {D δ : ℝ} (dp : 0 ≤ D) (d : 0 < δ) :
    ∃ J : ℝ, 0 ≤ J ∧ (D+1)*exp (-(1/4:ℝ)*J) ≤ δ := by
  let J := 4 * max 0 (log ((D+1)/δ))
  refine ⟨J,by unfold J; positivity,?_⟩
  have t : -(1/4:ℝ)*J ≤ -log ((D+1)/δ) := by
    unfold J
    linarith only [le_max_right (0:ℝ) (log ((D+1)/δ))]
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr t) (by positivity : 0 ≤ D+1)).trans
  rw [exp_neg,exp_log (by positivity),inv_div]
  exact le_of_eq (by field_simp)

#print axioms reverse_suffix_of_shave
#print axioms reverse_shave_width
end KiwiLean.R033
