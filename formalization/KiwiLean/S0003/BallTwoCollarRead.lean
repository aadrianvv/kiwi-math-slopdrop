import KiwiLean.S0003.BallTwoCollarRay
import KiwiLean.S0003.BallSoftFarIntegral
/-! Genuine physical inner-ball mass charged to one larger ball. The
energy coefficient is quadratic in the *inner* radius and the remaining
mass coefficient scales like the volume ratio, including at the origin. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

theorem actual_nested_ball_mass (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H-1=β+1) (F:H→ℝ) (D:H→H→L[ℝ]ℝ)
    (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D) (a:H) {h L:ℝ} (h0:0≤h) (hl:h≤L) (lp:0<L):
    (∫x in closedBall a h,(F x)^2 ∂μ) ≤
      (2*h^2/(β:ℝ))*ballDirichlet μ D a (2*L) +
      (2*h^(β+2)/L^(β+2))*(∫x in closedBall a (2*L),(F x)^2 ∂μ) :=by
  let V:=fun x:H=>D (a+x)
  let W:=fun x:H=>F (a+x)
  let c:=2*h^2/(β:ℝ)
  let b:=2*h^(β+2)/L^(β+2)
  have fc:Continuous F:=continuous_iff_continuousAt.mpr (fun x=>(hd x).continuousAt)
  have vc:Continuous V :=by unfold V;fun_prop
  have wc:Continuous W :=by unfold W;fun_prop
  have hv (x:H) : HasFDerivAt W (V x) x :=by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id,V,W] using
      (hd (a+x)).comp x ((hasFDerivAt_id x).const_add a)
  let f:=fun θ:sphere (0:H) 1=>rayRead β V θ.val (2*L)
  let g:=fun (r:ℝ) (θ:sphere (0:H) 1)=>massRead β W θ.val r
  have If:Integrable f μ.toSphere :=by simpa only [integrableOn_univ] using
    (rayRead_continuous β V vc (2*L)).continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ
  have Ig (r:ℝ):Integrable (g r) μ.toSphere :=by simpa only [integrableOn_univ] using
    (massRead_continuous β W wc r).continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ
  have p (θ:sphere (0:H) 1):g h θ ≤ c*f θ+b*g (2*L) θ :=by
    have sn:‖(θ:H)‖=1:=by simpa only [Metric.mem_sphere,dist_zero_right] using θ.property
    exact nested_ray_mass β bp h0 hl lp W V hv vc θ.val sn
  have q:=integral_mono (Ig h) ((If.const_mul c).add ((Ig (2*L)).const_mul b)) p
  change (∫θ:sphere (0:H) 1,g h θ ∂μ.toSphere) ≤
    ∫θ:sphere (0:H) 1,c*f θ+b*g (2*L) θ ∂μ.toSphere at q
  rw [integral_add (If.const_mul c) ((Ig (2*L)).const_mul b),integral_const_mul,integral_const_mul] at q
  have t0:0≤2*L:=by linarith
  rw [actual_centered_mass μ β dim F fc a h0,actual_centered_energy μ β dim D dc a t0,
    actual_centered_mass μ β dim F fc a t0]
  exact q

#print axioms actual_nested_ball_mass
end KiwiLean.S0003
