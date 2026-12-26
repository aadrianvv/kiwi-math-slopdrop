import KiwiLean.S0003.BallTestIntegral
import KiwiLean.S0003.BallFarRay
/-! Genuine physical Haar energies. A large common exterior trace cannot
make the two local costs disappear, because even a single large trace has
a sharp outside Dirichlet cost. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

theorem actual_far_trace (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H-1=β+1) (F:H→ℝ) (D:H→H→L[ℝ]ℝ)
    (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D) (a:H) {T:ℝ} (t24:24≤T)
    (dom:∀x∈closedBall a 1,1≤F x) (vanish:∀θ:H,‖θ‖=1→F (a+T • θ)=0) :
    (3/4:ℝ)*β*μ.toSphere.real univ ≤ ballDirichlet μ D a 24 + ballDirichlet μ D a T/8 := by
  let V:=fun x:H=>D (a+x)
  have vc:Continuous V :=by unfold V; fun_prop
  have hv (x:H) : HasFDerivAt (fun z:H=>F (a+z)) (V x) x :=by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id,V] using
      (hd (a+x)).comp x ((hasFDerivAt_id x).const_add a)
  let f:=fun (r:ℝ) (θ:sphere (0:H) 1)=>rayRead β V θ.val r
  have ig (r:ℝ):Integrable (f r) μ.toSphere := by
    simpa only [integrableOn_univ] using
      (rayRead_continuous β V vc r).continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ
  have p (θ:sphere (0:H) 1): (3/4:ℝ)*β ≤ f 24 θ + f T θ/8 :=by
    have sn:‖(θ:H)‖=1:=by simpa only [Metric.mem_sphere,dist_zero_right] using θ.property
    have h:a+(θ:H) ∈ closedBall a 1:=by simp [Metric.mem_closedBall,dist_eq_norm,sn]
    exact far_trace_budget β bp t24 (fun z:H=>F (a+z)) V hv vc θ.val sn (dom _ h) (vanish _ sn)
  have q:=integral_mono (integrable_const ((3/4:ℝ)*β)) ((ig 24).add ((ig T).div_const 8)) p
  change (∫_:sphere (0:H) 1,(3/4:ℝ)*β ∂μ.toSphere) ≤
    ∫θ:sphere (0:H) 1,f 24 θ+f T θ/8 ∂μ.toSphere at q
  rw [integral_const,integral_add (ig 24) ((ig T).div_const 8),integral_div] at q
  change μ.toSphere.real univ*((3/4:ℝ)*β) ≤ _ at q
  rw [actual_centered_energy μ β dim D dc a (by norm_num : (0:ℝ)≤24),
      actual_centered_energy μ β dim D dc a (by linarith : 0≤T)]
  dsimp only [f,V] at q
  linarith only [q]

theorem actual_far_ball_energy (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H-1=β+1) (F:H→ℝ) (D:H→H→L[ℝ]ℝ)
    (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D) (gi:Integrable (fun x:H=>‖D x‖^2) μ)
    (a b:H) (sep:48<dist a b) {T:ℝ} (t24:24≤T)
    (dom:∀x∈(closedBall a 1 ∪ closedBall b 1),1≤F x)
    (va:∀θ:H,‖θ‖=1→F (a+T • θ)=0) (vb:∀θ:H,‖θ‖=1→F (b+T • θ)=0) :
    (6/5:ℝ)*β*μ.toSphere.real univ ≤ ∫x,‖D x‖^2 ∂μ := by
  have A:=actual_far_trace μ β bp dim F D hd dc a t24 (fun x h=>dom x (Or.inl h)) va
  have B:=actual_far_trace μ β bp dim F D hd dc b t24 (fun x h=>dom x (Or.inr h)) vb
  have nonneg:0 ≤ᵐ[μ] (fun x:H=>‖D x‖^2) := Filter.Eventually.of_forall (fun x=>sq_nonneg _)
  have mono (z:H):ballDirichlet μ D z T ≤ ∫x,‖D x‖^2 ∂μ :=setIntegral_le_integral gi nonneg
  have dj:Disjoint (closedBall a 24) (closedBall b 24):=Metric.closedBall_disjoint_closedBall (by linarith)
  have sm:ballDirichlet μ D a 24 + ballDirichlet μ D b 24 ≤ ∫x,‖D x‖^2 ∂μ := by
    unfold ballDirichlet
    rw [←setIntegral_union dj measurableSet_closedBall gi.integrableOn gi.integrableOn]
    exact setIntegral_le_integral gi nonneg
  linarith only [A,B,mono a,mono b,sm]

#print axioms actual_far_trace
#print axioms actual_far_ball_energy
end KiwiLean.S0003
