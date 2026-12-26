import KiwiLean.S0003.GenuineNewtonCharge
/-! Correct unit Dirac in the original Riemannian volume even in a
nonorthonormal chart. The normalized physical density is nonnegative,
has total mass one for every sufficiently small positive regularization,
and converges weakly to the genuine point mass at the chart center. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric MeasureTheory Real Filter Manifold
open scoped ENNReal Bundle NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
    [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
theorem physical_probability_newton_charge (ν:Measure M) (vol:HasRiemannianChartVolume I ν) (o:M)
    {R:ℝ} (rp:0<R) (ct:closedBall ((extChartAt I o) o) R⊆(extChartAt I o).target)
    (jc:ContinuousOn (fun x=>(chartGramDensity I o x).toReal) (closedBall ((extChartAt I o) o) R))
    (jp:0<(chartGramDensity I o ((extChartAt I o) o)).toReal) (F:M→ℝ) (fc:Continuous F):
    let e:=extChartAt I o
    let B:=e.symm '' closedBall (e o) R
    let C:=(volume:Measure E).toSphere.real univ
    let ρ:=fun s:ℝ=>fun p:M=>C⁻¹*newtonMollifier (Module.finrank ℝ E) s ‖e p-e o‖
    let m:=fun s:ℝ=>∫p in B,ρ s p ∂ν
    (∀ᶠs in 𝓝[>](0:ℝ), (∀p,0≤(m s)⁻¹*ρ s p) ∧ (∫p in B,(m s)⁻¹*ρ s p ∂ν)=1) ∧
    Tendsto (fun s:ℝ=>∫p in B,((m s)⁻¹*ρ s p)*F p ∂ν) (𝓝[>]0) (𝓝 (F o)):=by
  intro e B C ρ m
  let J:=(chartGramDensity I o (e o)).toReal
  have raw:=true_positive_newton_charge ν vol o rp ct jc F fc
  change Tendsto (fun s:ℝ=>∫p in B,ρ s p*F p ∂ν) (𝓝[>]0) (𝓝 (J*F o)) at raw
  have mass:Tendsto m (𝓝[>]0) (𝓝 J):=by
    have H:=true_positive_newton_charge ν vol o rp ct jc (fun _=>1) continuous_const
    simpa only [mul_one] using H
  have j0:J≠0:=jp.ne'
  constructor
  · filter_upwards [mass.eventually (Ioi_mem_nhds jp)] with s h
    have hp:0<m s:=h
    refine ⟨fun p=>mul_nonneg (inv_nonneg.mpr hp.le) (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (newton_mollifier_nonneg ..)),?_⟩
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hp.ne'
  · have H: Tendsto (fun s:ℝ=>(m s)⁻¹ * (∫p in B,ρ s p*F p ∂ν)) (𝓝[>]0) (𝓝 (F o)):=by
      simpa only [←mul_assoc,inv_mul_cancel₀ j0,one_mul] using (mass.inv₀ j0).mul raw
    apply H.congr
    intro s
    rw [←integral_const_mul]
    apply setIntegral_congr_fun (by exact (isCompact_closedBall _ _ |>.image_of_continuousOn
      ((continuousOn_extChartAt_symm o).mono ct)).measurableSet)
    intro p _
    ring

#print axioms physical_probability_newton_charge
end KiwiLean.S0003

