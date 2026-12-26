import KiwiLean.S0003.RiemannianVolumePatch
import KiwiLean.S0003.LocalChartTotalization
/-! Read any compact subpatch of a genuine Riemannian volume by the
finite positive Haar mass of its coordinate shadow. Crucially, a partial
chart need be measurable only on its actual support. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M]

set_option backward.isDefEq.respectTransparency false in
theorem true_chart_patch_mass (ν:Measure M) (vol:HasRiemannianChartVolume I ν) (o:M)
    (C:Set E) (cc:IsCompact C) (ct:C⊆(extChartAt I o).target)
    {K L:ℝ≥0} (lp:0<L)
    (fw:∀x∈C,‖mfderivWithin 𝓘(ℝ,E) I (extChartAt I o).symm (range I) x‖₊≤K)
    (bk:∀x∈C,‖mfderiv I 𝓘(ℝ,E) (extChartAt I o) ((extChartAt I o).symm x)‖₊≤L):
    let d:=Module.finrank ℝ E
    (↑((L^d)⁻¹:ℝ≥0):ℝ≥0∞)*(volume C)≤ν ((extChartAt I o).symm '' C) ∧
    ν ((extChartAt I o).symm '' C)≤(↑(K^d:ℝ≥0):ℝ≥0∞)*(volume C):=by
  intro d
  let J:=chartGramDensity I o
  let ρ:Measure E:=volume.restrict C
  have mem:∀ᵐx ∂ρ,x∈C:=ae_restrict_mem cc.measurableSet
  have D (x:E) (hx:x∈C): (↑((L^d)⁻¹:ℝ≥0):ℝ≥0∞)≤J x ∧ J x≤(↑(K^d:ℝ≥0):ℝ≥0∞):=
    true_chart_density_window o x (ct hx) lp (fw x hx) (bk x hx)
  obtain ⟨Φ,fm,_,push⟩:=local_chart_totalization C cc.measurableSet (extChartAt I o).symm
    ((continuousOn_extChartAt_symm o).mono ct) o
  have hi:=congrArg (fun m:Measure M=>m univ) ((push volume J).trans (vol o C cc ct))
  rw [Measure.map_apply fm MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] at hi
  have lo:((↑((L^d)⁻¹:ℝ≥0):ℝ≥0∞) • ρ)≤ρ.withDensity J:=by
    rw [←withDensity_const]
    exact withDensity_mono (mem.mono fun x hx=>(D x hx).1)
  have up:(ρ.withDensity J)≤((↑(K^d:ℝ≥0):ℝ≥0∞) • ρ):=by
    rw [←withDensity_const]
    exact withDensity_mono (mem.mono fun x hx=>(D x hx).2)
  change ρ.withDensity J univ=ν ((extChartAt I o).symm '' C) at hi
  constructor
  · rw [←hi]
    simpa only [Measure.smul_apply,smul_eq_mul,ρ,Measure.restrict_apply_univ] using lo univ
  · rw [←hi]
    simpa only [Measure.smul_apply,smul_eq_mul,ρ,Measure.restrict_apply_univ] using up univ

#print axioms true_chart_patch_mass
end KiwiLean.S0003
