import KiwiLean.R398.TransformError
import KiwiLean.R398.WiredPower

/-!
# An explicit real-variable error for the smoothed site observable

The coefficient is the positive test transform at the pole times
3/(8π). We retain the two different error scales until after the
domain radius has been compared with the common mesoscopic scale.
-/

namespace KiwiLean.R398.Arm.Transform

open KiwiLean.R404.Triangular Set Complex MeasureTheory
open scoped Real
noncomputable section

def lead : ℝ := (coefficient (spectrum 6)).re

theorem lead_positive : 0 < lead ∧ coefficient (spectrum 6) = (lead : ℂ) := by
  obtain ⟨c,cp,h⟩ := spectrum_pos 6
  have eq : coefficient (spectrum 6) = ((c * residue : ℝ) : ℂ) := by
    rw [coefficient,h,ofReal_mul]
  rw [lead,eq,ofReal_re]
  exact ⟨mul_pos cp residue_pos,rfl⟩

theorem pole_power {y : ℝ} (p : 0 < y) :
    exp (pole * Real.log y) = ((1/y^armExponent : ℝ) : ℂ) := by
  rw [Real.rpow_def_of_pos p,one_div,ofReal_inv,ofReal_exp,← Complex.exp_neg,pole]
  push_cast
  congr 1
  ring

theorem frequency_error :
    ∃ B : ℝ, 0 < B ∧ ∀ {U : Set Site} {ℓ e : ℝ}, U.Finite → 0 < ℓ → ℓ ≤ radius U →
      Accurate U e → let y := radius U / ℓ
      |smooth window ℓ U - lead / y ^ armExponent| ≤ y * e * cost + B / y := by
  obtain ⟨B,bp,model_bound⟩ := model_estimate (spectrum_diffOn 6) spectrum_decay
  refine ⟨B,bp,?_⟩
  intro U ℓ e fin lp le est y
  have rp := lp.trans_le le
  have yp : 0 < y := div_pos rp lp
  have ge : 1 ≤ y := (one_le_div lp).mpr le
  have x := Real.log_nonneg ge
  have site := transported fin est (Real.log y)
  have main := model_bound (Real.log y) x
  have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add site main)
  rw [site_inversion fin rp lp,lead_positive.2,pole_power yp,Real.exp_neg,Real.exp_log yp,
    ← div_eq_mul_inv] at h
  have eq : (2*π:ℂ) * smooth window ℓ U - (lead:ℂ) * ((2*π:ℂ) * ((1/y^armExponent:ℝ):ℂ)) =
      ((2*π:ℝ):ℂ) * ((smooth window ℓ U - lead / y^armExponent:ℝ):ℂ) := by
    push_cast
    ring
  rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*π),
    Complex.norm_real,Real.norm_eq_abs] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi])).trans h

theorem relative_convert {U : Set Site} {ℓ B e : ℝ} (lp : 0 < ℓ) (le : ℓ ≤ radius U)
    (bp : 0 < B) (en : 0 ≤ e)
    (bound : let y := radius U/ℓ
             |smooth window ℓ U - lead / y ^ armExponent| ≤ y * e * cost + B / y) :
    let y := radius U/ℓ
    |testMass window U ℓ / (lead * ℓ ^ armExponent) - 1| ≤
      (y^2 * e * cost + B * y^(-(1/2:ℝ))) / lead := by
  intro y
  have rp := lp.trans_le le
  have yp : 0 < y := div_pos rp lp
  have ge : 1 ≤ y := (one_le_div lp).mpr le
  have ap := Real.rpow_pos_of_pos yp armExponent
  have a := Real.rpow_pos_of_pos lp armExponent
  have kp := lead_positive.1
  have eq : testMass window U ℓ / (lead * ℓ ^ armExponent) - 1 =
      y ^ armExponent * (smooth window ℓ U - lead / y ^ armExponent) / lead := by
    have mul : radius U ^ armExponent = y ^ armExponent * ℓ ^ armExponent := by
      rw [← Real.mul_rpow yp.le lp.le,show y * ℓ = radius U from div_mul_cancel₀ _ lp.ne']
    rw [testMass,mul]
    field_simp
  have one : y ^ armExponent ≤ y :=
    Real.rpow_le_self_of_one_le ge (by unfold armExponent;norm_num)
  have two : y ^ armExponent / y ≤ y ^ (-(1/2:ℝ)) := by
    rw [← Real.rpow_sub_one yp.ne']
    exact Real.rpow_le_rpow_of_exponent_le ge (by unfold armExponent;norm_num)
  rw [eq,abs_div,abs_of_pos kp,abs_mul,abs_of_pos ap]
  apply div_le_div_of_nonneg_right _ kp.le
  refine (mul_le_mul_of_nonneg_left bound ap.le).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right one (mul_nonneg (mul_nonneg yp.le en) cost_nonneg)
  have h₂ := mul_le_mul_of_nonneg_left two bp.le
  change y^armExponent * (y*e*cost+B/y) ≤ _
  rw [mul_add,mul_div_assoc',mul_comm _ B,mul_div_assoc]
  linarith only [h₁,h₂]

end
end KiwiLean.R398.Arm.Transform
