import KiwiLean.S0003.BallRayTest
/-! An all-radii trace budget (no independence and no pointwise
bound assumed at the intermediate sphere). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Metric MeasureTheory Set intervalIntegral
open scoped Interval
variable {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem far_trace_budget (β:ℕ) (bp:0<β) {T:ℝ} (t24:24≤T)
    (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D)
    (θ:H) (one:‖θ‖=1) (inward:1≤F θ) (vanish:F (T • θ)=0) :
    (3/4:ℝ)*β ≤ rayRead β D θ 24 + rayRead β D θ T / 8 := by
  let y:=F ((24:ℝ) • θ)
  have inner: (β:ℝ)*(F θ-y)^2 ≤ rayRead β D θ 24 :=by
    simpa only [one_pow,mul_one,one_smul,y] using
      actual_ray_contrast β bp zero_lt_one (by norm_num : (1:ℝ)≤24) F D hd dc θ one
  have outer: (β:ℝ)*(24:ℝ)^β*y^2 ≤ rayRead β D θ T :=by
    simpa only [vanish,sub_zero,y] using
      actual_ray_contrast β bp (by norm_num : (0:ℝ)<24) t24 F D hd dc θ one
  have b0:0≤(β:ℝ):=Nat.cast_nonneg β
  have p:(24:ℝ)≤24^β:=by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤24) bp
  have sl:= (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p b0) (sq_nonneg y)).trans outer
  have z:(3/4:ℝ)≤(F θ-y)^2+3*y^2:=by
    nlinarith only [sq_nonneg (F θ/2-2*y),sq_nonneg (F θ-1),inward]
  nlinarith only [mul_le_mul_of_nonneg_left z b0,inner,sl]

#print axioms far_trace_budget
end KiwiLean.S0003
