import KiwiLean.S0003.BallTwoCap
import KiwiLean.S0003.BallShellTangent
/-! Genuine Euclidean obstacle-capacity lower to sharp first order, with
no boundary regularity of the obstacle. Each radial point may lie anywhere
in the actual target. All angular integration and the test-function
infimum are taken here, rather than postulated as a shape formula. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
open scoped ContDiff
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

theorem actual_star_capacity_lower (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H=β+2) (A:Set H) {B:ℝ} (b0:0<B) (bounded:A⊆closedBall (0:H) B)
    (R:sphere (0:H) 1→ℝ) (rc:Continuous R) (pos:∀θ,0<R θ) (bound:∀θ,R θ≤50)
    (star:∀θ:sphere (0:H) 1,R θ • θ.val∈A):
    (β:ℝ)/2*(∫θ:sphere (0:H) 1,(R θ)^β ∂μ.toSphere) ≤ smoothCapacity μ A :=by
  apply le_csInf (actual_bump_cost μ b0 bounded)
  rintro u ⟨F,sm,comp,dom,rfl⟩
  let D:=fderiv ℝ F
  have dc:Continuous D := sm.continuous_fderiv (by simp)
  have hd (x:H):HasFDerivAt F (D x) x := (sm.differentiable (by simp)).differentiableAt.hasFDerivAt
  have cg:HasCompactSupport (fun x:H=>‖D x‖^2) :=
    (comp.fderiv (𝕜:=ℝ)).comp_left (g:=fun L:H→L[ℝ]ℝ=>‖L‖^2) (by simp)
  have gi:Integrable (fun x:H=>‖D x‖^2) μ := (dc.norm.pow 2).integrable_of_hasCompactSupport cg
  obtain ⟨T,T50,v0,-⟩:=compact_two_horizon F comp (0:H)
  let f:=fun θ:sphere (0:H) 1=>rayRead β D θ.val T
  let z:=fun θ:sphere (0:H) 1=>(R θ)^β
  have fi:Integrable f μ.toSphere :=by simpa only [integrableOn_univ] using
    (rayRead_continuous β D dc T).continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ
  have zc:Continuous z:=by unfold z;fun_prop
  have zi:Integrable z μ.toSphere:=integrableOn_univ.mp
    (zc.continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ)
  have p (θ:sphere (0:H) 1):(β:ℝ)*z θ ≤ f θ:=by
    have sn:‖(θ:H)‖=1:=by simpa only [Metric.mem_sphere,dist_zero_right] using θ.property
    exact actual_ray_read β bp (pos θ) ((bound θ).trans T50) F D hd dc θ.val sn (dom _ (star θ)) (v0 _ sn)
  have q:=integral_mono (zi.const_mul (β:ℝ)) fi p
  change (∫θ:sphere (0:H) 1,(β:ℝ)*z θ ∂μ.toSphere)≤∫θ:sphere (0:H) 1,f θ ∂μ.toSphere at q
  rw [integral_const_mul] at q
  have eq:=actual_centered_energy μ β (by omega : Module.finrank ℝ H-1=β+1) D dc 0 (by linarith : 0≤T)
  simp only [zero_add] at eq
  have le:(β:ℝ)*(∫θ:sphere (0:H) 1,z θ ∂μ.toSphere)≤ballDirichlet μ D 0 T:=q.trans_eq eq.symm
  have hard:ballDirichlet μ D 0 T≤∫x,‖D x‖^2 ∂μ:=setIntegral_le_integral gi (Filter.Eventually.of_forall (fun _=>sq_nonneg _))
  change (β:ℝ)/2*(∫θ:sphere (0:H) 1,z θ ∂μ.toSphere)≤(∫x,‖D x‖^2 ∂μ)/2
  linarith only [le.trans hard]

theorem actual_star_capacity_tangent (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H=β+2) (A:Set H) {B:ℝ} (b0:0<B) (bounded:A⊆closedBall (0:H) B)
    (R f:sphere (0:H) 1→ℝ) (rc:Continuous R) (fc:Continuous f) {δ err:ℝ}
    (pos:∀θ,0<R θ) (bound:∀θ,R θ≤50) (lower:∀θ,1+δ*f θ-err≤R θ)
    (star:∀θ:sphere (0:H) 1,R θ • θ.val∈A):
    (β:ℝ)/2*(μ.toSphere.real univ+(β:ℝ)*δ*(∫θ,f θ ∂μ.toSphere)-(β:ℝ)*err*μ.toSphere.real univ)
      ≤ smoothCapacity μ A :=by
  have fi:Integrable f μ.toSphere:=integrableOn_univ.mp
    (fc.continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ)
  have zc:Continuous (fun θ:sphere (0:H) 1=>(R θ)^β):=by fun_prop
  have ri:Integrable (fun θ=>(R θ)^β) μ.toSphere:=integrableOn_univ.mp
    (zc.continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ)
  exact (mul_le_mul_of_nonneg_left (integrated_shell_tangent μ.toSphere β R f (fun θ=>(pos θ).le) lower ri fi)
    (div_nonneg (Nat.cast_nonneg β) (by norm_num))).trans
      (actual_star_capacity_lower μ β bp dim A b0 bounded R rc pos bound star)

#print axioms actual_star_capacity_lower
#print axioms actual_star_capacity_tangent
end KiwiLean.S0003
