import KiwiLean.S0005.Scaling

/-! # The unnormalized planar heat kernel and Brownian increments -/
noncomputable section
namespace KiwiLean.S0005.Cut
open ProbabilityTheory MeasureTheory Real
set_option autoImplicit false

def heat (a : ℝ) (z : ℂ) : ℝ := exp (-‖z‖^2 / (2*a)) / a

theorem heat_pos {a : ℝ} (ha : 0 < a) (z : ℂ) : 0 < heat a z := by
  unfold heat
  positivity

theorem heat_le {a : ℝ} (ha : 0 < a) (z : ℂ) : heat a z ≤ 1 / a := by
  exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) ha.le

private def coord (a x : ℝ) := exp (-x^2 / (2*a))

private theorem convolve {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (x : ℝ) :
    ∫ y, coord a (x + √d*y) ∂gaussianReal 0 1 = √(a/(a+d)) * coord (a+d) x := by
  let v : NNReal := ⟨a/(a+d),by positivity⟩
  let m := -x*√d/(a+d)
  have vp : 0 < (v:ℝ) := by change 0 < a/(a+d); positivity
  have vn : v ≠ 0 := ne_of_gt (show 0 < v from vp)
  have e (y : ℝ) : gaussianPDFReal 0 1 y • coord a (x + √d*y) =
      (√(a/(a+d)) * coord (a+d) x) * gaussianPDFReal m v y := by
    simp only [smul_eq_mul,gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one,coord]
    rw [sqrt_mul (by positivity : 0 ≤ 2*π),mul_inv]
    have eq : -y^2 / 2 + -(x+√d*y)^2 / (2*a) =
        -x^2 / (2*(a+d)) + -(y-m)^2 / (2*(v:ℝ)) := by
      rw [show (v:ℝ) = a/(a+d) from rfl]
      unfold m
      field_simp
      ring_nf
      rw [Real.sq_sqrt hd]
      ring
    rw [mul_assoc, ← exp_add, eq, exp_add]
    change _ = √(v:ℝ) * _ * _
    have hv := (Real.sqrt_pos.mpr vp).ne'
    field_simp
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [e]
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ vn,mul_one]

private theorem split_heat (a : ℝ) (x : ℂ) :
    heat a x = (coord a x.re * coord a x.im) / a := by
  unfold heat coord
  rw [← exp_add,Complex.sq_norm,Complex.normSq_apply]
  congr 2
  ring

theorem heat_step {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (x : ℂ) :
    ∫ y, heat a (x+y) ∂planeNormal d = heat (a+d) x := by
  rw [planeNormal, integral_map (by unfold planeStep; fun_prop)
    (show AEStronglyMeasurable (fun y => heat a (x+y)) _ from
      (show Measurable (fun y => heat a (x+y)) by unfold heat; fun_prop).aestronglyMeasurable)]
  have eq (z : ℝ × ℝ) : heat a (x + planeStep d z) =
      (coord a (x.re+√d*z.1) * coord a (x.im+√d*z.2)) / a := by
    rw [split_heat]
    simp [planeStep]
  simp_rw [eq]
  rw [integral_div,normalPair,
    integral_prod_mul (fun y => coord a (x.re+√d*y)) (fun y => coord a (x.im+√d*y)),
    convolve ha hd,convolve ha hd,split_heat]
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (by positivity)]
  field_simp

#print axioms heat_step
end KiwiLean.S0005.Cut
