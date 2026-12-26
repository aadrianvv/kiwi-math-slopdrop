import KiwiLean.S0003.GenuineRiemannianChart
import KiwiLean.S0003.GenuineChartDifferential
import KiwiLean.S0003.LocalChartTotalization
import KiwiLean.S0003.LocalChartCutoff
/-! Genuine smooth, measurable representatives on one constrained chart.
The dominating metric for distance and the squared distortion of the
actual covector are obtained from the *same* differential of the original
chart; the closed compact core has its exact original volume push. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter MeasureTheory Manifold
open scoped Bundle Manifold Topology NNReal ENNReal
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  {I:ModelWithCorners ℝ E H} [PseudoMetricSpace M] [ChartedSpace H M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun (x:M)=>TangentSpace I x)]
  [IsManifold I 1 M] [IsRiemannianManifold I M]

set_option backward.isDefEq.respectTransparency false in
theorem true_local_riemannian_chart (o:M) {C U:Set E} (cc:IsCompact C) (cu:C⊆U)
    (uo:IsOpen U) (cv:Convex ℝ U) (ut:U⊆(extChartAt I o).target)
    (f:M→ℝ) (df:ContMDiff I 𝓘(ℝ,ℝ) 1 f) {K:ℝ≥0}
    (bound:∀x∈U,‖mfderivWithin 𝓘(ℝ,E) I (extChartAt I o).symm (range I) x‖₊≤K):
    ∃ (Φ:E→M) (B:E→ℝ),Measurable Φ ∧ ContDiff ℝ 1 B ∧ EqOn Φ (extChartAt I o).symm C ∧
      LipschitzOnWith K Φ C ∧ EqOn B (f∘Φ) C ∧
      (∀x∈C,‖fderiv ℝ B x‖^2≤(K:ℝ)^2*‖mvfderiv I f (Φ x)‖^2) ∧
      ∀(μ:Measure E) (J:E→ℝ≥0∞),((μ.restrict C).withDensity J).map Φ=
        ((μ.restrict C).withDensity J).map (extChartAt I o).symm :=by
  let φ: E→M:=(extChartAt I o).symm
  have sm:ContDiffOn ℝ 1 (f∘φ) U:=contMDiffOn_iff_contDiffOn.mp
    (df.comp_contMDiffOn ((contMDiffOn_extChartAt_symm o).mono ut))
  obtain ⟨B,bc,read⟩:=local_chart_derivative_read cc uo cu (f∘φ) sm
  have con:ContinuousOn φ C:=(continuousOn_extChartAt_symm (I:=I) o).mono (cu.trans ut)
  obtain ⟨Φ,fm,same,push⟩:=local_chart_totalization C cc.measurableSet φ con o
  have l:=true_chart_geodesic_lipschitz o cv ut (K:=K) (fun x hx=>by exact_mod_cast bound x hx)
  refine ⟨Φ,B,fm,bc,same,?_,?_,?_,push⟩
  · intro x hx y hy
    rw [same hx,same hy]
    exact l (cu hx) (cu hy)
  · intro x hx
    simpa only [Function.comp_apply,same hx] using (read x hx).1
  · intro x hx
    have mem:range I∈𝓝 x:=Filter.mem_of_superset (uo.mem_nhds (cu hx)) (ut.trans (extChartAt_target_subset_range o))
    rw [(read x hx).2,same hx]
    exact true_chart_dirichlet_density o f x (ut (cu hx)) mem (df.mdifferentiable one_ne_zero _)
      K.coe_nonneg (by exact_mod_cast bound x (cu hx))

#print axioms true_local_riemannian_chart
end KiwiLean.S0003
