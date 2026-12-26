import KiwiLean.S0003.BallRayGeometry
import KiwiLean.S0003.RadialContrast
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Genuine radial Dirichlet read on a smooth test admissible for the
union of two unit balls. Its angular average is over Haar surface measure. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Metric MeasureTheory Set intervalIntegral
open scoped Interval
variable {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def rayRead (β:ℕ) (D:H→H→L[ℝ]ℝ) (θ:H) (T:ℝ):ℝ :=
  ∫x in (0:ℝ)..T,x^(β+1)*‖D (x • θ)‖^2

theorem actual_ray_contrast (β:ℕ) (bp:0<β) {R T:ℝ} (rp:0<R) (rt:R≤T)
    (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D)
    (θ:H) (one:‖θ‖=1) :
    (β:ℝ)*R^β*(F (R • θ)-F (T • θ))^2 ≤ rayRead β D θ T := by
  let g:=fun x:ℝ=>D (x • θ) θ
  have ds (x:ℝ):HasDerivAt (fun y:ℝ=>F (y • θ)) (g x) x:=by
    apply (hd (x • θ)).comp_hasDerivAt x
    simpa only [id_eq,one_smul] using (hasDerivAt_id x).smul_const θ
  have gc:Continuous g :=by unfold g;fun_prop
  have cc:Continuous (fun x:ℝ=>x^(β+1)*‖D (x • θ)‖^2) := by fun_prop
  have cg:Continuous (fun x:ℝ=>x^(β+1)*(g x)^2) :=by fun_prop
  have h:=radial_contrast β bp rp rt (fun y:ℝ=>F (y • θ)) g (fun x _=>ds x) gc.continuousOn
  apply h.trans
  calc
    _ ≤ ∫x in R..T,x^(β+1)*‖D (x • θ)‖^2 := by
      apply intervalIntegral.integral_mono_on rt (cg.intervalIntegrable R T) (cc.intervalIntegrable R T)
      intro x hx
      have g0:|g x|≤‖D (x • θ)‖:=by
        simpa only [g,Real.norm_eq_abs,one,mul_one] using (D (x • θ)).le_opNorm θ
      have gs: (g x)^2 ≤ ‖D (x • θ)‖^2 :=by
        rw [←sq_abs (g x)]; exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr g0
      exact mul_le_mul_of_nonneg_left gs (pow_nonneg (rp.trans_le hx.1).le _)
    _ ≤ _ := by
      unfold rayRead
      rw [←intervalIntegral.integral_add_adjacent_intervals
        (cc.intervalIntegrable (a:=0) (b:=R)) (cc.intervalIntegrable (a:=R) (b:=T))]
      apply le_add_of_nonneg_left
      exact intervalIntegral.integral_nonneg rp.le (fun x hx=>mul_nonneg (pow_nonneg hx.1 _) (sq_nonneg _))

theorem actual_ray_read (β:ℕ) (bp:0<β) {R T:ℝ} (rp:0<R) (rt:R≤T)
    (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D)
    (θ:H) (one:‖θ‖=1) (inward:1≤F (R • θ)) (vanish:F (T • θ)=0) :
    (β:ℝ)*R^β ≤ rayRead β D θ T := by
  have h:=actual_ray_contrast β bp rp rt F D hd dc θ one
  rw [vanish,sub_zero] at h
  have z:(1:ℝ)≤(F (R • θ))^2:=by nlinarith only [inward,sq_nonneg (F (R • θ)-1)]
  exact (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg β) (pow_nonneg rp.le _)) z).trans h

/-- Near and moderate separations: a real price for every smooth test, not a
variation formula. In particular this works even when the unions have ridges. -/
theorem two_ball_ray_floor (β:ℕ) (bp:0<β) (F:H→ℝ) (D:H→H→L[ℝ]ℝ)
    (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D) {e:H} (_one:‖e‖=1)
    {t T:ℝ} (t0:0≤t) (t4:t≤50) (T4:50≤T)
    (dom:∀x∈(closedBall (0:H) 1 ∪ closedBall (t • e) 1),1≤F x)
    (zero:∀θ:H, ‖θ‖=1→F (T • θ)=0) {θ:H} (unit:‖θ‖=1) :
    (β:ℝ) ≤ rayRead β D θ T ∧
    (dist θ e ≤ 1/50 → (β:ℝ)*(1+49*t/50) ≤ rayRead β D θ T) := by
  constructor
  · have onePoint: θ∈closedBall (0:H) 1:=by simp only [Metric.mem_closedBall,dist_zero_right,unit,le_refl]
    simpa only [one_pow,mul_one] using actual_ray_read β bp zero_lt_one
      (by linarith : 1≤T) F D hd dc θ unit (by rw [one_smul];exact dom θ (Or.inl onePoint))
      (zero θ unit)
  · intro close
    have rr:1 ≤ 1+49*t/50:=by linarith
    have p:=cap_ray_hits_second_ball unit close t0 t4
    have floor:= actual_ray_read β bp (zero_lt_one.trans_le rr)
      (by linarith : 1+49*t/50≤T) F D hd dc θ unit (dom _ (Or.inr p)) (zero θ unit)
    apply le_trans _ floor
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg β)
    simpa only [pow_one] using pow_le_pow_right₀ rr bp

#print axioms actual_ray_contrast
#print axioms actual_ray_read
#print axioms two_ball_ray_floor
end KiwiLean.S0003
