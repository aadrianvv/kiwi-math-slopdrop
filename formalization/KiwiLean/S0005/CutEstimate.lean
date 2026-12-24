import KiwiLean.S0005.CutPotential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Two logarithmic estimates for the finite heat potential -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Real Set
set_option autoImplicit false

variable {a b k : ℝ}

theorem heat_on (ha : 0 < a) (hab : a ≤ b) (z : ℂ) :
    IntervalIntegrable (fun u => heat u z) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have pos : ∀ u ∈ Icc a b, u ≠ 0 := fun u h => (ha.trans_le h.1).ne'
  unfold heat
  fun_prop (disch := intros; simp_all)

theorem pot_nonneg (ha : 0 < a) (hab : a ≤ b) (z : ℂ) : 0 ≤ pot a b z :=
  intervalIntegral.integral_nonneg hab fun _ hu => (heat_pos (ha.trans_le hu.1) z).le

theorem pot_upper (ha : 0 < a) (hab : a ≤ b) {z : ℂ}
    (hk : 0 ≤ k) (hle : 2*k ≤ ‖z‖^2) :
    pot a b z ≤ log ((b+k)/(a+k)) := by
  have hb := ha.trans_le hab
  rw [← integral_one_div_of_pos (add_pos_of_pos_of_nonneg ha hk)
    (add_pos_of_pos_of_nonneg hb hk),← intervalIntegral.integral_comp_add_right (fun u => 1/u) k]
  have h : ContinuousOn (fun u => 1/(u+k)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_id.add continuousOn_const)
      fun u hu => (add_pos_of_pos_of_nonneg (ha.trans_le hu.1) hk).ne'
  apply intervalIntegral.integral_mono_on hab (heat_on ha hab z) h.intervalIntegrable
  intro u hu
  have hu' := ha.trans_le hu.1
  unfold heat
  rw [neg_div,exp_neg,← one_div,div_div]
  have hl := Real.add_one_le_exp (‖z‖^2 / (2*u))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hl hu'.le,
    show ‖z‖^2 / (2*u) * u = ‖z‖^2 / 2 by field_simp]

theorem pot_lower (ha : 0 < a) (hab : a ≤ b) {z : ℂ}
    (hle : ‖z‖^2 ≤ 2*k) : log (b/a) - k/a ≤ pot a b z := by
  let f := fun u : ℝ => log u + k/u
  let g := fun u : ℝ => 1/u - k/u^2
  have hb := ha.trans_le hab
  have pos : ∀ u ∈ uIcc a b, 0 < u := by
    rw [uIcc_of_le hab]
    exact fun _ h => ha.trans_le h.1
  have der (u : ℝ) (hu : u ∈ uIcc a b) : HasDerivAt f (g u) u := by
    have ne := (pos u hu).ne'
    convert (Real.hasDerivAt_log ne).add
      ((hasDerivAt_const u k).div (hasDerivAt_id' u) ne) using 1
    simp [g,sub_eq_add_neg,neg_div]
  have cont : ContinuousOn g (uIcc a b) := by
    exact (continuousOn_const.div continuousOn_id (fun u hu => (pos u hu).ne')).sub
      (continuousOn_const.div (continuousOn_id.pow 2) (fun u hu => pow_ne_zero _ (pos u hu).ne'))
  calc
    _ ≤ f b - f a := by
      unfold f
      rw [log_div hb.ne' ha.ne']
      have hk : 0 ≤ k := by nlinarith [sq_nonneg ‖z‖]
      linarith [div_nonneg hk hb.le]
    _ = ∫ u in a..b, g u :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt der cont.intervalIntegrable).symm
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hab cont.intervalIntegrable (heat_on ha hab z)
      intro u hu
      have up := ha.trans_le hu.1
      unfold g heat
      apply le_trans _ (div_le_div_of_nonneg_right (Real.add_one_le_exp _) up.le)
      field_simp
      linarith

#print axioms pot_lower
#print axioms pot_upper
end KiwiLean.S0005.Cut
