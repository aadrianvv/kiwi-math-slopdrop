import KiwiLean.S0003.BallRayTrace
/-! Genuine separated-ball radial trace without prescribed exterior values. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem far_pair_contrast (β:ℕ) (bp:0<β) {T:ℝ} (t24:24≤T)
    (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D)
    (θ:H) (one:‖θ‖=1) :
    (3/4:ℝ)*β*(F θ-F (T • θ))^2 ≤ rayRead β D θ 24 + rayRead β D θ T / 8 := by
  let y:=F ((24:ℝ) • θ)
  let z:=F (T • θ)
  have inner: (β:ℝ)*(F θ-y)^2 ≤ rayRead β D θ 24 :=by
    simpa only [one_pow,mul_one,one_smul,y] using
      actual_ray_contrast β bp zero_lt_one (by norm_num : (1:ℝ)≤24) F D hd dc θ one
  have outer: (β:ℝ)*(24:ℝ)^β*(y-z)^2 ≤ rayRead β D θ T :=
    actual_ray_contrast β bp (by norm_num : (0:ℝ)<24) t24 F D hd dc θ one
  have b0:=Nat.cast_nonneg (α:=ℝ) β
  have p:(24:ℝ)≤24^β:=by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤24) bp
  have sl:= (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p b0) (sq_nonneg (y-z))).trans outer
  have e:(3/4:ℝ)*(F θ-z)^2 ≤ (F θ-y)^2+3*(y-z)^2:=by
    nlinarith only [sq_nonneg (F θ/2-2*y+3*z/2)]
  change (3/4:ℝ)*β*(F θ-z)^2 ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left e b0,inner,sl]

theorem far_soft_trace_budget (β:ℕ) (bp:0<β) {L ε:ℝ} (l24:24≤L) (ep:0<ε) (e1:ε≤1)
    (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D)
    (θ:H) (one:‖θ‖=1) (inward:1≤F θ) :
    (3/4:ℝ)*β*(1-ε)≤rayRead β D θ 24 + rayRead β D θ (2*L)/8 +
      (((3/4:ℝ)*β/ε)/L^(β+2))*massRead β F θ (2*L) := by
  have lp:0<L:=by linarith
  have fc:Continuous F:=continuous_iff_continuousAt.mpr (fun x=>(hd x).continuousAt)
  apply ray_trace_into_volume (β+1) lp (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg β)) ep.le)
    (fun u:ℝ=>F (u • θ)) (by fun_prop)
  intro u hu
  have h:=far_pair_contrast β bp (l24.trans hu.1) F D hd dc θ one
  have k:=rayRead_mono_end β D dc θ (lp.le.trans hu.1) hu.2
  have y:=boundary_trace_young (v:=F (u • θ)) inward ep e1
  let a:ℝ:=(3/4:ℝ)*β
  have ap:0≤a:=mul_nonneg (by norm_num) (Nat.cast_nonneg β)
  calc
    _ ≤ a*((F θ-F (u • θ))^2+(F (u • θ))^2/ε) := mul_le_mul_of_nonneg_left y ap
    _ = a*(F θ-F (u • θ))^2+(a/ε)*(F (u • θ))^2 := by ring
    _ ≤ (rayRead β D θ 24+rayRead β D θ u/8) + (a/ε)*(F (u • θ))^2 := add_le_add h le_rfl
    _ ≤ _ := add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right k (by norm_num))) le_rfl

#print axioms far_pair_contrast
#print axioms far_soft_trace_budget
end KiwiLean.S0003
