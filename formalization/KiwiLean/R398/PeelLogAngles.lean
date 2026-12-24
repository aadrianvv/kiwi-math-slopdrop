import KiwiLean.R398.PeelLogBoundary

/-!
# The boundary cotangent kernel and the signed angle identity

Taking the imaginary part of the Herglotz integral at a retained
mark gives exactly (3), including the orientation-reversed version
needed for the clockwise other mark.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

theorem ray_exp (t : ℝ) : ray t = Complex.exp (t*Complex.I) := by
  simp [ray,circleMap]

theorem ray_add (a b : ℝ) : ray (a+b) = ray a * ray b := by
  rw [ray_exp,ray_exp,ray_exp,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem ray_trig (a : ℝ) : ray a = (cos a:ℂ) + (sin a:ℂ)*Complex.I := by
  rw [ray_exp,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

theorem ray_centered (x : ℝ) :
    (ray (-x) + ray x) / (ray (-x) - ray x) = Complex.I * (cot x:ℂ) := by
  rw [ray_trig,ray_trig,cos_neg,sin_neg,Complex.ofReal_neg,cot_eq_cos_div_sin,
    Complex.ofReal_div]
  by_cases h : sin x = 0
  · simp [h]
  have nz : (sin x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  have eq : ((cos x:ℂ) + -(sin x:ℂ)*Complex.I) - ((cos x:ℂ) + (sin x:ℂ)*Complex.I) =
      -2 * (sin x:ℂ) * Complex.I := by ring
  rw [eq]
  field_simp [Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]

theorem ray_herglotz (b t : ℝ) :
    herglotzRieszKernel 0 (ray b) (ray t) = Complex.I * (kernel (b-t):ℂ) := by
  let m := (t+b)/2
  let x := (b-t)/2
  have ht : ray t = ray m * ray (-x) := by rw [← ray_add,show m + -x=t by unfold m x;ring]
  have hb : ray b = ray m * ray x := by rw [← ray_add,show m+x=b by unfold m x;ring]
  have ne := norm_ne_zero_iff.mp ((ray_unit m).trans_ne one_ne_zero)
  rw [herglotzRieszKernel_def,sub_zero,sub_zero,ht,hb,← mul_add,← mul_sub,
    mul_div_mul_left _ _ ne,ray_centered]
  rfl

theorem kernel_neg (x : ℝ) : kernel (-x) = -kernel x := by
  simp [kernel,cot_eq_cos_div_sin,neg_div,div_neg]

namespace PositiveLog

variable {δ : ℝ} (L : PositiveLog δ)

theorem angle {b : ℝ} (away : L.Away b) :
    (L.H (ray b)).im = ∫ t, kernel (b-t) ∂L.measure := by
  have eq := Complex.imCLM.integral_comp_comm (L.integrable away)
  rw [← L.boundary away,integral,← Complex.imCLM_apply,← eq]
  simp only [ray_herglotz,Complex.imCLM_apply,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,zero_mul,one_mul,zero_add]

theorem reverse_angle {b : ℝ} (away : L.Away (-b)) :
    -(L.H (ray (-b))).im = ∫ t, kernel (b-(-1)*t) ∂L.measure := by
  rw [L.angle away,← integral_neg]
  apply integral_congr_ae
  filter_upwards with t
  rw [← kernel_neg,show -(-b-t) = b-(-1)*t by ring]

end PositiveLog
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
