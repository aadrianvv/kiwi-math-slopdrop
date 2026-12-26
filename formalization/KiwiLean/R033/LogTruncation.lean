import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
/-! Genuine logarithmic-moment truncation bounds at the scales used by
the non-Gaussian Kac coupling. Estimates are with respect to the given
distribution and do not assume any extra power moment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal ProbabilityTheory
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}

def clipped (x:Ω→ℝ) (A:ℝ) (w:Ω):ℝ := if |x w|≤A then x w else 0
def momentLoad (x:Ω→ℝ) (γ:ℝ) (w:Ω):ℝ := x w^2 * log (2+|x w|)^γ

omit [MeasurableSpace Ω] in
theorem clip_pointwise (x:Ω→ℝ) {γ t:ℝ} (hg:0≤γ) (ht:0<t) (w:Ω) :
    t^γ*(x w-clipped x (exp t) w)^2 ≤ momentLoad x γ w := by
  have C:0<2+|x w|:=by positivity
  have B:0≤log (2+|x w|):=Real.log_nonneg (by linarith [abs_nonneg (x w)])
  by_cases h:|x w|≤exp t
  · simp only [clipped,ite_eq_left h,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,momentLoad]
    positivity
  · have ex:exp t≤2+|x w|:=by linarith [lt_of_not_ge h]
    have l:t≤log (2+|x w|):=(le_log_iff_exp_le C).2 ex
    simp only [clipped,ite_eq_right h,sub_zero,momentLoad]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right (rpow_le_rpow ht.le l hg) (sq_nonneg (x w))

theorem log_tail_energy (x:Ω→ℝ) {γ t:ℝ} (hg:0≤γ) (ht:0<t)
    (moment:Integrable (momentLoad x γ) μ) :
    ∫w,(x w-clipped x (exp t) w)^2 ∂μ ≤ (∫w,momentLoad x γ w ∂μ)/t^γ := by
  apply (le_div_iff₀ (rpow_pos_of_pos ht _)).2
  rw [mul_comm,← MeasureTheory.integral_const_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _=>by positivity) moment
    (Eventually.of_forall (clip_pointwise x hg ht))

def blockLog (i:ℕ):ℝ := (((i:ℝ)+1)*log 2)/8

theorem dyadic_tail_energy (x:Ω→ℝ) {γ:ℝ} (hg:0≤γ) (moment:Integrable (momentLoad x γ) μ)
    (i:ℕ) :
    ∫w,(x w-clipped x (exp (blockLog i)) w)^2 ∂μ ≤
      ((∫w,momentLoad x γ w ∂μ)/(log 2/8)^γ) / ((i:ℝ)+1)^γ := by
  have lp:0<log (2:ℝ):=log_pos (by norm_num)
  have C:0<blockLog i:=by unfold blockLog;positivity
  have E:blockLog i=((i:ℝ)+1)*(log 2/8):=by unfold blockLog;ring
  refine (log_tail_energy x hg C moment).trans_eq ?_
  rw [E,Real.mul_rpow (by positivity) (by positivity)]
  ring
#print axioms log_tail_energy
#print axioms dyadic_tail_energy
end KiwiLean.R033
