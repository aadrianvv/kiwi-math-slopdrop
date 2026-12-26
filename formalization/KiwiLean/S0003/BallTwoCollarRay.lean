import KiwiLean.S0003.BallRayTrace
/-! Honest two-collar trace: the large collar need not be disjoint;
only its energy, multiplied by a small inverse-capacity factor, is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set intervalIntegral
variable {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem nested_trace (β:ℕ) (bp:0<β) {r L:ℝ} (rp:0<r) (rl:r≤L)
    (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D)
    (θ:H) (one:‖θ‖=1) :
    (β:ℝ)*r^β*(F (r • θ))^2 ≤ 2*rayRead β D θ (2*L) +
      (2*(β:ℝ)*r^β/L^(β+2))*massRead β F θ (2*L) :=by
  let a:ℝ:=(β:ℝ)*r^β
  have ap:0≤a:=mul_nonneg (Nat.cast_nonneg β) (pow_nonneg rp.le _)
  have fc:Continuous F:=continuous_iff_continuousAt.mpr (fun x=>(hd x).continuousAt)
  apply ray_trace_into_volume (β+1) (rp.trans_le rl) (show 0≤2*(β:ℝ)*r^β by positivity)
    (fun u:ℝ=>F (u • θ)) (by fun_prop)
  intro u hu
  have h:=actual_ray_contrast β bp rp (rl.trans hu.1) F D hd dc θ one
  have k:=rayRead_mono_end β D dc θ ((rp.trans_le (rl.trans hu.1)).le) hu.2
  have y:(F (r • θ))^2 ≤ 2*(F (r • θ)-F (u • θ))^2+2*(F (u • θ))^2:=by
    nlinarith only [sq_nonneg (F (r • θ)-2*F (u • θ))]
  dsimp only [a] at ap
  nlinarith only [mul_le_mul_of_nonneg_left y ap,h,k]

/-- True mass in a mesoscopic ray segment is bounded by the energy in
a larger collar times the inner radius squared, plus the outer ordinary
squared mass times the d-dimensional volume ratio. -/
theorem nested_ray_mass (β:ℕ) (bp:0<β) {h L:ℝ} (h0:0≤h) (hl:h≤L) (lp:0<L)
    (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D)
    (θ:H) (one:‖θ‖=1) :
    massRead β F θ h ≤ (2*h^2/(β:ℝ))*rayRead β D θ (2*L) +
      (2*h^(β+2)/L^(β+2))*massRead β F θ (2*L) :=by
  let E:=rayRead β D θ (2*L)
  let V:=massRead β F θ (2*L)
  let A:=2/(β:ℝ)*E
  let B:=2/L^(β+2)*V
  have bn:0<(β:ℝ):=by exact_mod_cast bp
  have e0:0≤E:=intervalIntegral.integral_nonneg (by linarith : 0≤2*L)
    (fun _ hx=>mul_nonneg (pow_nonneg hx.1 _) (sq_nonneg _))
  have v0:0≤V:=massRead_nonneg β F θ (by linarith)
  have a0:0≤A:=by unfold A;positivity
  have b0:0≤B:=by unfold B;positivity
  have fc:Continuous F:=continuous_iff_continuousAt.mpr (fun x=>(hd x).continuousAt)
  have ct:Continuous (fun x:ℝ=>x^(β+1)*(F (x • θ))^2):=by fun_prop
  have pt (x:ℝ) (hx:x∈Icc 0 h):x^(β+1)*(F (x • θ))^2 ≤ A*h+B*h^(β+1) :=by
    by_cases zero:x=0
    · simp only [zero,zero_pow (Nat.succ_ne_zero β),zero_mul]
      exact add_nonneg (mul_nonneg a0 h0) (mul_nonneg b0 (pow_nonneg h0 _))
    have xp:0<x:=lt_of_le_of_ne hx.1 (Ne.symm zero)
    have raw:=nested_trace β bp xp (hx.2.trans hl) F D hd dc θ one
    change (β:ℝ)*x^β*(F (x • θ))^2 ≤ 2*E+(2*(β:ℝ)*x^β/L^(β+2))*V at raw
    have q:=mul_le_mul_of_nonneg_right raw (div_nonneg xp.le bn.le)
    calc
      _ = ((β:ℝ)*x^β*(F (x • θ))^2)*(x/β) :=by rw [pow_succ];field_simp
      _ ≤ _ := q
      _ = A*x+B*x^(β+1) :=by unfold A B;rw [pow_succ];field_simp;ring
      _ ≤ _ :=add_le_add (mul_le_mul_of_nonneg_left hx.2 a0)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp.le hx.2 _) b0)
  have I:=intervalIntegral.integral_mono_on (μ:=volume) h0 (ct.intervalIntegrable 0 h)
    (intervalIntegrable_const (c:=A*h+B*h^(β+1))) pt
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at I
  change _ ≤ (2*h^2/(β:ℝ))*E+(2*h^(β+2)/L^(β+2))*V
  exact I.trans_eq (by unfold A B;rw [show h^(β+2)=h^(β+1)*h from pow_succ ..];ring)

#print axioms nested_trace
#print axioms nested_ray_mass
end KiwiLean.S0003
