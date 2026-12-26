import KiwiLean.S0003.GenuineChartJacobian
/-! The canonical coordinate characterization of an *unnormalized*
Riemannian volume; this is not an arbitrary positive Jacobian assumption.
For an oriented chart, the density is the absolute determinant; in
general its square is the Gram determinant in the actual tangent metric.
The choice of totalized chart outside a compact patch is irrelevant. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M]

def chartGramDensity (I:ModelWithCorners ℝ E H) [RiemannianBundle (fun (x:M)=>TangentSpace I x)]
    (o:M) (x:E):ℝ≥0∞:=ENNReal.ofReal (chartVolumeDifferential I o x).toLinearMap.normDet

def HasRiemannianChartVolume (I:ModelWithCorners ℝ E H) [RiemannianBundle (fun (x:M)=>TangentSpace I x)]
    (ν:Measure M):Prop:=
  ∀(o:M) (C:Set E),IsCompact C→C⊆(extChartAt I o).target→
    ((volume.restrict C).withDensity (chartGramDensity I o)).map (extChartAt I o).symm=
      ν.restrict ((extChartAt I o).symm '' C)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] in
set_option backward.isDefEq.respectTransparency false in
theorem true_chart_density_window (o:M) (x:E) (hx:x∈(extChartAt I o).target)
    {K L:ℝ≥0} (lp:0<L) (fwd:‖mfderivWithin 𝓘(ℝ,E) I (extChartAt I o).symm (range I) x‖₊≤K)
    (back:‖mfderiv I 𝓘(ℝ,E) (extChartAt I o) ((extChartAt I o).symm x)‖₊≤L):
    let d:=Module.finrank ℝ E
    (↑((L^d)⁻¹:ℝ≥0):ℝ≥0∞)≤chartGramDensity I o x ∧ chartGramDensity I o x≤(↑(K^d):ℝ≥0∞):=by
  let d:=Module.finrank ℝ E
  let V:ℝ≥0∞:=↑(L^d:ℝ≥0)
  have vn:V≠0:=by dsimp only [V];exact_mod_cast pow_ne_zero d lp.ne'
  have vf:V≠⊤:=ENNReal.coe_ne_top
  obtain ⟨top,bot⟩:=true_chart_jacobian_bounds o x hx fwd back
  have B:1≤V*chartGramDensity I o x:=by simpa only [V,d,chartGramDensity,ENNReal.coe_pow] using bot
  have lb:=mul_le_mul_right B V⁻¹
  rw [mul_one,←mul_assoc,ENNReal.inv_mul_cancel vn vf,one_mul] at lb
  exact ⟨by rwa [ENNReal.coe_inv (pow_ne_zero d lp.ne')],by simpa only [d,chartGramDensity,ENNReal.coe_pow] using top⟩

#print axioms true_chart_density_window
end KiwiLean.S0003
