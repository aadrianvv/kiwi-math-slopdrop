import KiwiLean.R033.ReverseShave
import KiwiLean.R033.PrefixClock

/-! Translate the moving right part of a finite barrier into the
suffix. After the finite interval the suffix may be set to zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real

def forwardAdjusted (hi : ℝ) (f g y : ℝ → ℝ) (t : ℝ) :=
  if t ≤ hi then y t + f t - g t else 0

theorem forward_suffix_of_shave {D δ J lo s hi : ℝ} (dp : 0 ≤ D) (jp : 0 ≤ J)
    (margin : (D+1)*exp (-(1/4:ℝ)*J) ≤ δ) (ls : lo ≤ s) (sh : s ≤ hi)
    (f g x y : ℝ → ℝ) (fp : ∀ t, 0 ≤ f t) (agree : EqOn f g (Icc lo s))
    (low : ∀ t, s ≤ t → |x t| ≤ D*exp (-(t-s)/2))
    (high : ∀ t, t ≤ s → |y t| ≤ D*exp (-2*(s-t)))
    (shave : ∀ t ∈ Icc lo hi, x t + y t ≤ radialShave s (1/4) δ g t) :
    goodSuffix lo s J D (1/2) f (forwardAdjusted hi f g y) := by
  have tight (t) (ht : s ≤ t) (th : t ≤ hi) :
      forwardAdjusted hi f g y t ≤ radialShave s (1/4) δ f t + D*exp (-(t-s)/2) := by
    have read := shave t ⟨ls.trans ht,th⟩
    rw [forwardAdjusted,ite_eq_left th,radialShave]
    rw [radialShave] at read
    linarith only [read,(neg_le_abs _).trans (low t ht)]
  have pos : 0 ≤ δ := (mul_nonneg (by positivity) (exp_pos _).le).trans margin
  refine ⟨?_,?_,?_⟩
  · intro t h
    rw [forwardAdjusted,ite_eq_left (h.2.trans sh),agree h,add_sub_cancel_right,
      abs_of_nonpos (sub_nonpos.mpr h.2)]
    exact (high t h.2).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [h.2])) dp)
  · intro t h
    by_cases th : t ≤ hi
    · apply (tight t h.1 th).trans
      apply add_le_add
      · exact sub_le_self _ (mul_nonneg pos (exp_pos _).le)
      apply mul_le_of_le_one_right dp
      exact exp_le_one_iff.mpr (by linarith only [h.1])
    rw [forwardAdjusted,ite_eq_right th]
    exact add_nonneg (fp t) dp
  intro t ht
  by_cases th : t ≤ hi
  · have st := (le_add_of_nonneg_right jp).trans ht
    have far : J ≤ |t-s| := by
      rw [abs_of_nonneg (sub_nonneg.mpr st)]
      linarith only [ht]
    have w := far_shave_dominates (by norm_num : (0:ℝ)<1/4)
      (by positivity : 0 ≤ D+1) margin far f
    rw [abs_of_nonneg (sub_nonneg.mpr st),show -(2*(1/4:ℝ)) * (t-s) = -(t-s)/2 by ring] at w
    linarith only [tight t st th,w,exp_pos (-(t-s)/2)]
  rw [forwardAdjusted,ite_eq_right th]
  exact fp t

#print axioms forward_suffix_of_shave
end KiwiLean.R033
