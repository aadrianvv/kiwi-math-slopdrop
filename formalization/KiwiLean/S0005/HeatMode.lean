import KiwiLean.S0005.HeatVariation

/-! S0005. The heat identity for every radial lift and angular
frequency, by the change of variable from scale to variance. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Set Filter Heat Real
set_option autoImplicit false

theorem heat_integral (i : Mode) (z : ℂ) (t : ℝ) :
    (∫ w, i.H (z+w) ∂planeNormal t) = ∫ p, i.H (ray z (√t) p) ∂normalPair := by
  rw [planeNormal,integral_map (show Measurable (planeStep t) by unfold planeStep; fun_prop).aemeasurable]
  · rfl
  have hm : Measurable (fun w : ℂ => i.H (z+w)) :=
    (measurable_harmonic (2*i.p) i.k).comp (measurable_const.add measurable_id)
  exact hm.aestronglyMeasurable

theorem heat_mode (i : Mode) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    (∫ w, i.up.H (z+w) ∂planeNormal t) - i.up.H z =
      (i.lap:ℂ) * ∫ s in Icc (0:ℝ) t, ∫ w, i.H (z+w) ∂planeNormal s := by
  let g (s : ℝ) := ∫ w, i.H (z+w) ∂planeNormal s
  have P := sqrt_nonneg t
  have e := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := 0) (b := √t) (f := fun x : ℝ => x^2) (f' := fun x => 2*x) (g := g)
    (by fun_prop) (fun x _ => by simpa using! (hasDerivAt_id' x).pow 2)
    (fun x hx => mul_nonneg (by norm_num) ((min_eq_left P).symm.le.trans hx.1.le))
  simp only [zero_pow (by decide : 2 ≠ 0),sq_sqrt ht.le,Function.comp_apply] at e
  rw [heat_integral,variation _ _ P,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.le,
    ← e,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le P] at hr
  dsimp only [g]
  rw [heat_integral,sqrt_sq hr.1,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

#print axioms heat_mode
end KiwiLean.S0005
