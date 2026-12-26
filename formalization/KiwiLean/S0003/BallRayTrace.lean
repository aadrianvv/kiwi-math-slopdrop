import KiwiLean.S0003.BallRayTest
import KiwiLean.S0003.BallAverageTrace
/-! Remove zero boundary values from the local primal capacity estimate using
the actual squared-test volume instead of a hypothetical small trace. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set intervalIntegral
variable {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def massRead (β:ℕ) (F:H→ℝ) (θ:H) (T:ℝ) : ℝ :=
  ∫u in (0:ℝ)..T,u^(β+1)*(F (u • θ))^2

theorem rayRead_mono_end (β:ℕ) (D:H→H→L[ℝ]ℝ) (dc:Continuous D) (θ:H)
    {r t:ℝ} (rp:0≤r) (rt:r≤t):rayRead β D θ r≤rayRead β D θ t := by
  have cc:Continuous (fun x:ℝ=>x^(β+1)*‖D (x • θ)‖^2):=by fun_prop
  unfold rayRead
  rw [←intervalIntegral.integral_add_adjacent_intervals (cc.intervalIntegrable (μ:=volume) 0 r) (cc.intervalIntegrable r t)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg rt
    (fun x hx=>mul_nonneg (pow_nonneg (rp.trans hx.1) _) (sq_nonneg _)))

theorem massRead_nonneg (β:ℕ) (F:H→ℝ) (θ:H) {T:ℝ} (t0:0≤T) :
    0≤massRead β F θ T :=intervalIntegral.integral_nonneg t0
      (fun _ hx=>mul_nonneg (pow_nonneg hx.1 _) (sq_nonneg _))

/-- The soft payoff on a true ray is controlled from one finite chart;
the only correction is its genuine L² mass with the exact volume power. -/
theorem actual_ray_soft_price (β:ℕ) (bp:0<β) {R L ε:ℝ} (rp:0<R) (rl:R≤L)
    (ep:0<ε) (e1:ε≤1) (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x)
    (dc:Continuous D) (θ:H) (one:‖θ‖=1) (inward:1≤F (R • θ)):
    (β:ℝ)*R^β*(1-ε)≤rayRead β D θ (2*L) +
      (((β:ℝ)*R^β/ε)/L^(β+2))*massRead β F θ (2*L) := by
  let a:ℝ:=(β:ℝ)*R^β
  have ap:0≤a:=mul_nonneg (Nat.cast_nonneg β) (pow_nonneg rp.le _)
  have fcont:Continuous F:=continuous_iff_continuousAt.mpr (fun x=>(hd x).continuousAt)
  apply ray_trace_into_volume (β+1) (rp.trans_le rl) (div_nonneg ap ep.le)
    (fun u:ℝ=>F (u • θ)) (by fun_prop)
  intro u hu
  have h:=actual_ray_contrast β bp rp (rl.trans hu.1) F D hd dc θ one
  have k:=rayRead_mono_end β D dc θ ((rp.trans_le (rl.trans hu.1)).le) hu.2
  have y:=boundary_trace_young (v:=F (u • θ)) inward ep e1
  calc
    _ ≤ a*((F (R • θ)-F (u • θ))^2+(F (u • θ))^2/ε) := mul_le_mul_of_nonneg_left y ap
    _ = a*(F (R • θ)-F (u • θ))^2+(a/ε)*(F (u • θ))^2 := by ring
    _ ≤ _ := add_le_add (h.trans k) le_rfl

#print axioms actual_ray_soft_price
end KiwiLean.S0003
