import KiwiLean.S0003.RadialContrast
/-! Average over genuine exterior radii before the angular integral.
No common choice of pointwise traces, and no global zero-boundary
condition, is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set intervalIntegral

theorem boundary_trace_young {u v ε:ℝ} (u1:1≤u) (ep:0<ε) (e1:ε≤1):
    1-ε≤(u-v)^2+v^2/ε := by
  have us:(1:ℝ)≤u^2:=by nlinarith only [sq_nonneg (u-1),u1]
  calc
    _ ≤ (1-ε)*u^2 := le_mul_of_one_le_right (sub_nonneg.mpr e1) us
    _ ≤ _ := by
      apply le_of_mul_le_mul_right _ ep
      have q:v^2/ε*ε=v^2:=div_mul_cancel₀ _ ep.ne'
      rw [add_mul,q]
      nlinarith only [sq_nonneg (ε*u-v),mul_nonneg ep.le (sq_nonneg v)]

/-- If every exterior radius in [L,2L] pays a trace price, replace it
by the actual volume-weighted mass on [0,2L]. The constant is exactly
L^{-(p+1)}, including the gain from the width of the annulus. -/
theorem ray_trace_into_volume (p:ℕ) {L S c A:ℝ} (lp:0<L) (c0:0≤c)
    (F:ℝ→ℝ) (fc:Continuous F) (all:∀u∈Icc L (2*L), A≤S+c*(F u)^2) :
    A≤S+(c/L^(p+1))*(∫u in (0:ℝ)..2*L,u^p*(F u)^2) := by
  have ll:L≤2*L:=by linarith
  have cc:Continuous (fun u:ℝ=>u^p*(F u)^2):=by fun_prop
  have p0:0≤L^p:=pow_nonneg lp.le _
  have pt (u:ℝ) (hu:u∈Icc L (2*L)): L^p*(A-S) ≤ c*(u^p*(F u)^2) :=by
    have hh:=mul_le_mul_of_nonneg_left (all u hu) p0
    have pp: L^p≤u^p:=pow_le_pow_left₀ lp.le hu.1 _
    have qq:=mul_le_mul_of_nonneg_right pp (mul_nonneg c0 (sq_nonneg (F u)))
    nlinarith only [hh,qq]
  have I:=intervalIntegral.integral_mono_on (μ:=volume) ll
    (intervalIntegrable_const (a:=L) (b:=2*L) (c:=L^p*(A-S)))
    ((cc.intervalIntegrable L (2*L)).const_mul c) pt
  rw [intervalIntegral.integral_const,intervalIntegral.integral_const_mul] at I
  have p2:0≤∫u in (0:ℝ)..L,u^p*(F u)^2:=intervalIntegral.integral_nonneg lp.le
    (fun u hu=>mul_nonneg (pow_nonneg hu.1 _) (sq_nonneg _))
  have J:=intervalIntegral.integral_add_adjacent_intervals (cc.intervalIntegrable (μ:=volume) 0 L) (cc.intervalIntegrable L (2*L))
  have Jle:(∫u in L..2*L,u^p*(F u)^2) ≤ ∫u in (0:ℝ)..2*L,u^p*(F u)^2:=by linarith only [J,p2]
  have cs:=mul_le_mul_of_nonneg_left Jle c0
  have P:0<L^(p+1):=pow_pos lp _
  apply le_of_mul_le_mul_right _ P
  have inv: c/L^(p+1)*(∫u in (0:ℝ)..2*L,u^p*(F u)^2)*L^(p+1)
      =c*(∫u in (0:ℝ)..2*L,u^p*(F u)^2):=by field_simp
  rw [add_mul,inv,pow_succ]
  simp only [smul_eq_mul] at I
  nlinarith only [I,cs]

#print axioms boundary_trace_young
#print axioms ray_trace_into_volume
end KiwiLean.S0003
