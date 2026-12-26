import KiwiLean.S0003.RadialRayPrice
/-! Dirichlet resistance for the actual difference of two arbitrary traces. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set intervalIntegral
open scoped Interval
theorem radial_contrast (β:ℕ) (bp:0<β) {R T:ℝ} (rp:0<R) (rt:R≤T)
    (F g:ℝ→ℝ) (der:∀x∈uIcc R T, HasDerivAt F (g x) x)
    (gc:ContinuousOn g (uIcc R T)) :
    (β:ℝ)*R^β*(F R-F T)^2 ≤ ∫ x in R..T,x^(β+1)*(g x)^2 := by
  let a:=F R-F T
  by_cases az:a=0
  · have eq:F R-F T=0:=az
    rw [eq,zero_pow (by decide : 2≠0),mul_zero]
    exact intervalIntegral.integral_nonneg rt (fun x hx=>mul_nonneg (pow_nonneg (rp.trans_le hx.1).le _) (sq_nonneg _))
  have di (x:ℝ) (hx:x∈uIcc R T): HasDerivAt (fun y=>(F y-F T)/a) (g x/a) x :=
    ((der x hx).sub_const (F T)).div_const a
  have first:1≤(F R-F T)/a := by change 1≤a/a; rw [div_self az]
  have h:=radial_ray_energy β bp rp rt (fun x=>(F x-F T)/a) (fun x=>g x/a)
    di (gc.div_const a) first (by simp)
  have f:(fun x:ℝ=>x^(β+1)*(g x/a)^2) = fun x=>(a⁻¹)^2*(x^(β+1)*(g x)^2):=by
    funext x; ring
  rw [f,intervalIntegral.integral_const_mul] at h
  have p:=mul_le_mul_of_nonneg_right h (sq_nonneg a)
  have ca:(a⁻¹)^2*a^2=1:=by field_simp
  calc
    _ ≤ _ := p
    _ = _ := by rw [mul_right_comm,ca,one_mul]

#print axioms radial_contrast
end KiwiLean.S0003
