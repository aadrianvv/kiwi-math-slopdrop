import KiwiLean.S0003.PoincareHalfAverage
/-! Genuine local double-oscillation Poincaré inequality on each closed
norm ball, with no geometric spectral-gap hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem ball_pair_poincare (μ:Measure H) [μ.IsAddHaarMeasure] (a:H) {R:ℝ} (rp:0≤R)
    (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D):
    (∫y in closedBall a R,(∫x in closedBall a R,(F x-F y)^2 ∂μ) ∂μ) ≤
      μ.real (closedBall a R)*(4*(R^2*2^Module.finrank ℝ H)*(∫p in closedBall a R,‖D p‖^2 ∂μ)) :=by
  let C:=closedBall a R
  let ν:=μ.restrict C
  let E:=(R^2*2^Module.finrank ℝ H)*(∫p in C,‖D p‖^2 ∂μ)
  let W:=fun p:H×H=>(F p.2-F p.1)^2
  let G:=fun p:H×H=>(F (segmentRead p.2 p.1 (1/2))-F p.2)^2
  have cmp:IsCompact C:=isCompact_closedBall _ _
  have fc:Continuous F:=continuous_iff_continuousAt.mpr (fun x=>(hd x).continuousAt)
  have wc:Continuous W:=by unfold W;fun_prop
  have gc:Continuous G:=by unfold G segmentRead;fun_prop
  have ii {v:H×H→ℝ} (cont:Continuous v):Integrable v (ν.prod ν):=by
    change Integrable v ((μ.restrict C).prod (μ.restrict C))
    rw [Measure.prod_restrict]
    exact cont.continuousOn.integrableOn_compact (cmp.prod cmp)
  have wi:=ii wc
  have gi:=ii gc
  have gs:Integrable (fun p:H×H=>G p.swap) (ν.prod ν):=ii (gc.comp continuous_swap)
  have mid (x y:H):segmentRead x y (1/2)=segmentRead y x (1/2):=by unfold segmentRead;module
  have pt (p:H×H):W p≤2*(G p+G p.swap):=by
    dsimp only [W,G,Prod.swap]
    rw [mid p.1 p.2]
    nlinarith only [sq_nonneg (F p.1+F p.2-2*F (segmentRead p.2 p.1 (1/2)))]
  have sum:=integral_mono wi ((gi.add gs).const_mul 2) pt
  change _ ≤ ∫p,2*(G p+G p.swap) ∂ν.prod ν at sum
  rw [integral_const_mul,integral_add gi gs,integral_prod_swap G] at sum
  have roi: (∫z,G z ∂ν.prod ν)≤μ.real C*E:=by
    rw [integral_prod G gi]
    change (∫y in C,(∫x in C,G (y,x) ∂μ) ∂μ)≤_
    have h:=setIntegral_mono_on gi.integral_prod_left (integrableOn_const (s:=C) (μ:=μ) (C:=E) cmp.measure_lt_top.ne)
      (show MeasurableSet C from measurableSet_closedBall) (fun y hy=>half_ball_average μ a rp F D hd dc hy)
    simpa only [setIntegral_const,smul_eq_mul] using h
  change (∫y,(∫x,W (y,x) ∂ν) ∂ν)≤_
  rw [←integral_prod W wi]
  calc
    _ ≤ μ.real C*(4*E) := by linarith only [sum,roi]
    _ = _ := by dsimp only [E,C];ring

#print axioms ball_pair_poincare
end KiwiLean.S0003
