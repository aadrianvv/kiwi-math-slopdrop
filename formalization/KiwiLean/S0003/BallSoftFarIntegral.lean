import KiwiLean.S0003.BallSoftNear
import KiwiLean.S0003.BallSoftFarRay
/-! Translated true-volume terminal mass and the unprescribed exterior-trace
price at one of two separated centers. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

theorem actual_centered_mass (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ)
    (dim:Module.finrank ℝ H-1=β+1) (F:H→ℝ) (fc:Continuous F) (a:H) {T:ℝ} (t0:0≤T) :
    (∫x in closedBall a T,(F x)^2 ∂μ) =
      ∫θ:sphere (0:H) 1,massRead β (fun x=>F (a+x)) θ.val T ∂μ.toSphere := by
  let g:=fun x:H=>(F x)^2
  let K: H→ℝ := (closedBall a T).indicator g
  have iden: (fun x:H=>K (a+x))=(closedBall (0:H) T).indicator (fun x=>g (a+x)) := by
    funext x
    have d:dist (a+x) a=dist x 0:=by simp [dist_eq_norm]
    have m:(a+x)∈closedBall a T ↔ x∈closedBall (0:H) T:=by simp only [Metric.mem_closedBall,d]
    by_cases h:x∈closedBall (0:H) T
    · simp only [K,indicator_of_mem (m.mpr h),indicator_of_mem h]
    · simp only [K,indicator_of_notMem (m.not.mpr h),indicator_of_notMem h]
  calc
    _ = ∫x,K x ∂μ := (integral_indicator measurableSet_closedBall).symm
    _ = ∫x,K (a+x) ∂μ := (integral_add_left_eq_self K a).symm
    _ = ∫x in closedBall (0:H) T,g (a+x) ∂μ := by rw [iden,integral_indicator measurableSet_closedBall]
    _ = _ := actual_origin_mass μ β dim (fun x:H=>F (a+x)) (by fun_prop) t0

theorem actual_far_soft_trace (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H-1=β+1) (F:H→ℝ) (D:H→H→L[ℝ]ℝ)
    (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D) (a:H) {L ε:ℝ} (l24:24≤L) (ep:0<ε) (e1:ε≤1)
    (dom:∀x∈closedBall a 1,1≤F x) :
    (3/4:ℝ)*β*μ.toSphere.real univ*(1-ε) ≤ ballDirichlet μ D a 24 + ballDirichlet μ D a (2*L)/8 +
      (((3/4:ℝ)*β/ε)/L^(β+2))*(∫x in closedBall a (2*L),(F x)^2 ∂μ) :=by
  let V:=fun x:H=>D (a+x)
  let W:=fun x:H=>F (a+x)
  let c:=(3/4:ℝ)*β/ε/L^(β+2)
  have fc:Continuous F:=continuous_iff_continuousAt.mpr (fun x=>(hd x).continuousAt)
  have vc:Continuous V :=by unfold V;fun_prop
  have wc:Continuous W :=by unfold W;fun_prop
  have hv (x:H) : HasFDerivAt W (V x) x :=by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id,V,W,id_eq] using
      (hd (a+x)).comp x ((hasFDerivAt_id x).const_add a)
  let f:=fun (r:ℝ) (θ:sphere (0:H) 1)=>rayRead β V θ.val r
  let g:=fun θ:sphere (0:H) 1=>massRead β W θ.val (2*L)
  have ig (r:ℝ):Integrable (f r) μ.toSphere :=by simpa only [integrableOn_univ] using
    (rayRead_continuous β V vc r).continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ
  have ii:Integrable g μ.toSphere :=by simpa only [integrableOn_univ] using
    (massRead_continuous β W wc (2*L)).continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ
  have p (θ:sphere (0:H) 1): (3/4:ℝ)*β*(1-ε) ≤ f 24 θ+f (2*L) θ/8+c*g θ :=by
    have sn:‖(θ:H)‖=1:=by simpa only [Metric.mem_sphere,dist_zero_right] using θ.property
    have h:a+(θ:H) ∈ closedBall a 1:=by simp [Metric.mem_closedBall,dist_eq_norm,sn]
    exact far_soft_trace_budget β bp l24 ep e1 W V hv vc θ.val sn (dom _ h)
  have J:Integrable (fun θ:sphere (0:H) 1=>f 24 θ+f (2*L) θ/8) μ.toSphere :=
    (ig 24).add ((ig (2*L)).div_const 8)
  have q:=integral_mono (integrable_const _) (J.add (ii.const_mul c)) p
  change (∫_:sphere (0:H) 1,(3/4:ℝ)*β*(1-ε) ∂μ.toSphere) ≤
    ∫θ:sphere (0:H) 1,f 24 θ+f (2*L) θ/8+c*g θ ∂μ.toSphere at q
  rw [integral_const,integral_add J (ii.const_mul c),integral_const_mul,
    integral_add (ig 24) ((ig (2*L)).div_const 8),integral_div] at q
  change μ.toSphere.real univ*((3/4:ℝ)*β*(1-ε)) ≤ _ at q
  have t0:0≤2*L:=by linarith
  rw [actual_centered_energy μ β dim D dc a (by norm_num : (0:ℝ)≤24),
      actual_centered_energy μ β dim D dc a t0,actual_centered_mass μ β dim F fc a t0]
  dsimp only [c,f,g,W,V] at q
  linarith only [q]

#print axioms actual_centered_mass
#print axioms actual_far_soft_trace
end KiwiLean.S0003
