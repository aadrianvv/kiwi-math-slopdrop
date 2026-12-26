import KiwiLean.S0003.RiemannianVolumePatch
import KiwiLean.S0003.LocalChartTotalization
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
/-! Exact integration of real functions on a genuine compact Riemannian
volume patch. In particular a weight such as the positive regularized
Newtonian source is paid in the original Riemannian volume, not in an
unrelated Euclidean volume. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric MeasureTheory Real Manifold
open scoped ENNReal Bundle NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
theorem true_chart_integral_price (ν:Measure M) (vol:HasRiemannianChartVolume I ν) (o:M)
    (C:Set E) (cc:IsCompact C) (ct:C⊆(extChartAt I o).target)
    (jc:ContinuousOn (fun x=>(chartGramDensity I o x).toReal) C)
    (f:M→ℝ) (fm:AEStronglyMeasurable f (ν.restrict ((extChartAt I o).symm '' C))):
    (∫p in (extChartAt I o).symm '' C,f p ∂ν)=
      ∫x in C,(chartGramDensity I o x).toReal*f ((extChartAt I o).symm x) ∂volume:=by
  let e:=extChartAt I o
  let J:=chartGramDensity I o
  let ρ:Measure E:=volume.restrict C
  have jt (x:E): J x≠⊤:=ENNReal.ofReal_ne_top
  have Jm:AEMeasurable J ρ:=by
    have H:=((ENNReal.continuous_ofReal.comp_continuousOn jc).aemeasurable (μ:=volume) cc.measurableSet)
    apply H.congr
    filter_upwards with x
    exact ENNReal.ofReal_toReal (jt x)
  obtain ⟨Φ,pm,pe,pg⟩:=local_chart_totalization C cc.measurableSet e.symm
    ((continuousOn_extChartAt_symm o).mono ct) o
  have eq:(ρ.withDensity J).map Φ=ν.restrict (e.symm '' C):=(pg volume J).trans (vol o C cc ct)
  have f':AEStronglyMeasurable f ((ρ.withDensity J).map Φ):=eq.symm ▸ fm
  change (∫p, f p ∂ν.restrict (e.symm '' C))=_
  rw [←eq,integral_map pm.aemeasurable f',integral_withDensity_eq_integral_toReal_smul₀ Jm
    (Filter.Eventually.of_forall (fun x=>(jt x).lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) cc.measurableSet] with x hx
  rw [pe hx,smul_eq_mul]

#print axioms true_chart_integral_price
end KiwiLean.S0003
