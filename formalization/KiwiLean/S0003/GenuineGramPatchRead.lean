import KiwiLean.S0003.RiemannianVolumePatch
import KiwiLean.S0003.LocalChartTotalization
/-! Price of every Borel physical set on a compact genuine metric patch,
including the exact pulled-back measurable set even though the inverse
chart need not have an arbitrarily chosen globally measurable extension. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)]

def compactGramPatch (I:ModelWithCorners ℝ E H) [RiemannianBundle (fun (x:M)=>TangentSpace I x)]
    (o:M) (C:Set E):Measure M:=
  ((volume.restrict C).withDensity (chartGramDensity I o)).map (extChartAt I o).symm

theorem true_compact_patch_read (o:M) {C:Set E} (cp:IsCompact C) (ct:C⊆(extChartAt I o).target)
    {T:Set M} (mt:MeasurableSet T):
    MeasurableSet (C∩(extChartAt I o).symm ⁻¹' T) ∧ compactGramPatch I o C T=
      ∫⁻x in C∩(extChartAt I o).symm ⁻¹' T,chartGramDensity I o x ∂volume:=by
  let e:=extChartAt I o
  obtain ⟨Φ,fm,fe,price⟩:=local_chart_totalization C cp.measurableSet e.symm
    ((continuousOn_extChartAt_symm o).mono ct) o
  have inv:(Φ ⁻¹' T)∩C=C∩(e.symm ⁻¹' T):=by
    ext x;constructor
    · rintro ⟨h,hc⟩
      exact ⟨hc,show e.symm x∈T from fe hc ▸ h⟩
    · rintro ⟨hc,h⟩
      exact ⟨show Φ x∈T from (fe hc).symm ▸ h,hc⟩
  refine ⟨inv ▸ ((fm mt).inter cp.measurableSet),?_⟩
  unfold compactGramPatch
  rw [←price volume (chartGramDensity I o),Measure.map_apply fm mt,
    withDensity_apply _ (fm mt),Measure.restrict_restrict (fm mt),inv]

#print axioms true_compact_patch_read
end KiwiLean.S0003

