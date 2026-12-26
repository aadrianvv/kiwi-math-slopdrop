import KiwiLean.R406.KernelMoment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Evenness and strict positivity force a single positive moment root. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set MeasureTheory Real Filter
open scoped ENNReal Topology ComplexConjugate

namespace UnitMoment
variable {k : ℝ → ℝ} {a b : ℝ}

theorem cosh_integral (ha : UnitMoment k a) (K : PhaseKernel k) :
    (∫ t, k t * cosh (a*t)) = 1 := by
  let f (t : ℝ) := k t * exp (a*t)
  have int : Integrable f := by
    by_contra hi
    have H := integral_undef hi
    rw [show (∫ t, f t) = 1 from ha] at H
    exact one_ne_zero H
  have E (t : ℝ) : k t * cosh (a*t) = (f t + f (-t)) / 2 := by
    rw [cosh_eq]
    simp [f,K.even]; ring
  simp only [E]
  rw [integral_div,integral_add int int.comp_neg, integral_neg_eq_self,
    show (∫ t, f t) = 1 from ha]
  norm_num

theorem cosh_int (ha : UnitMoment k a) (K : PhaseKernel k) :
    Integrable (fun t => k t * cosh (a*t)) := by
  by_contra hi
  exact one_ne_zero ((ha.cosh_integral K).symm.trans (integral_undef hi))

theorem nonzero (ha : UnitMoment k a) (K : PhaseKernel k) : a ≠ 0 := by
  rintro rfl
  unfold UnitMoment at ha
  norm_num [K.mass] at ha

theorem not_lt (ha : UnitMoment k a) (hb : UnitMoment k b) (K : PhaseKernel k)
    (an : 0 ≤ a) : ¬ a < b := by
  intro ab
  let g (t : ℝ) := k t * cosh (b*t) - k t * cosh (a*t)
  have cg : Continuous g := (K.continuous.mul (continuous_cosh.comp
      (continuous_const.mul continuous_id'))).sub
      (K.continuous.mul (continuous_cosh.comp (continuous_const.mul continuous_id')))
  have gp (t : ℝ) (ht : t ≠ 0) : 0 < g t := by
    apply sub_pos.mpr
    apply mul_lt_mul_of_pos_left _ (K.pos t)
    rw [cosh_lt_cosh,abs_mul,abs_mul,abs_of_nonneg an,abs_of_pos (an.trans_lt ab)]
    exact mul_lt_mul_of_pos_right ab (abs_pos.mpr ht)
  have gn : 0 ≤ g := by
    intro t
    by_cases ht : t = 0
    · simp [g,ht]
    exact (gp t ht).le
  have I := integral_pos_of_integrable_nonneg_nonzero cg
    ((hb.cosh_int K).sub (ha.cosh_int K)) gn (gp 1 one_ne_zero).ne'
  unfold g at I
  rw [integral_sub (hb.cosh_int K) (ha.cosh_int K), hb.cosh_integral K, ha.cosh_integral K] at I
  simp at I

theorem unique (ha : UnitMoment k a) (hb : UnitMoment k b) (K : PhaseKernel k)
    (an : 0 ≤ a) (bn : 0 ≤ b) : a = b :=
  le_antisymm (le_of_not_gt (hb.not_lt ha K bn)) (le_of_not_gt (ha.not_lt hb K an))

end UnitMoment
end KiwiLean.R406
