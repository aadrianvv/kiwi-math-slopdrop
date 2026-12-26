import KiwiLean.S0003.RiemannianVolumePatch
import KiwiLean.S0003.VolumeChartTransitionRead
/-! Genuine coordinate change of the Riemannian Gram area element.
Both frames in the cancellation below are evaluated in the very same
tangent fiber. In particular no Euclidean coordinate norm is substituted
for the physical Riemannian metric. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I:ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M]

set_option backward.isDefEq.respectTransparency false in
theorem true_chart_density_frame (o:M) (x:E) (hx:x∈(extChartAt I o).target):
    chartGramDensity I o x=ENNReal.ofReal
      ((trivializationAt E (TangentSpace I) o).symmL ℝ ((extChartAt I o).symm x)).toLinearMap.normDet:=by
  let e:=extChartAt I o
  have pbase:e.symm x∈(chartAt H o).source:=by rw [←extChartAt_source I o];exact e.map_target hx
  have H:=TangentBundle.symmL_trivializationAt (I:=I) (x₀:=o) (x:=e.symm x) pbase
  have read:chartVolumeDifferential I o x=(trivializationAt E (TangentSpace I) o).symmL ℝ (e.symm x):=by
    ext v
    have h:=congrArg (fun A=>A v) H
    change (trivializationAt E (TangentSpace I) o).symmL ℝ (e.symm x) v =
      (mfderivWithin 𝓘(ℝ,E) I e.symm (range I) (e (e.symm x))) v at h
    rw [e.right_inv hx] at h
    exact h.symm
  exact congrArg (fun A=>ENNReal.ofReal A.toLinearMap.normDet) read

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x:M=>TangentSpace I x)] in
theorem true_transition_derivative [I.Boundaryless] (a b:M) (x:E)
    (hx:x∈(extChartAt I a).target) (hp:(extChartAt I a).symm x∈(extChartAt I b).source):
    let p:=(extChartAt I a).symm x
    fderiv ℝ ((extChartAt I b) ∘ (extChartAt I a).symm) x=
      ((trivializationAt E (TangentSpace I) b).continuousLinearMapAt ℝ p) ∘L
      ((trivializationAt E (TangentSpace I) a).symmL ℝ p):=by
  intro p
  let e:=extChartAt I a
  let g:=extChartAt I b
  let S:=NormedSpace.fromTangentSpace (𝕜:=ℝ) x
  have aBase:p∈(chartAt H a).source:=by rw [←extChartAt_source I a];exact e.map_target hx
  have bBase:p∈(chartAt H b).source:=by rw [←extChartAt_source I b];exact hp
  have u:UniqueMDiffWithinAt 𝓘(ℝ,E) (range I) x:=by rw [I.range_eq_univ];exact uniqueMDiffWithinAt_univ (I:=𝓘(ℝ,E)) (x:=x)
  have h:=mvfderiv_comp_mfderivWithin x (mdifferentiableAt_extChartAt (I:=I) bBase)
      (mdifferentiableWithinAt_extChartAt_symm hx) u
  rw [mvfderivWithin_eq_fderivWithin,I.range_eq_univ,fderivWithin_univ] at h
  have c:=TangentBundle.continuousLinearMapAt_trivializationAt (I:=I) (x₀:=b) bBase
  have d:=TangentBundle.symmL_trivializationAt (I:=I) (x₀:=a) (x:=p) aBase
  ext v
  have h':=congrArg (fun A=>A (S.symm v)) h
  have c':=congrArg (fun A=>A ((trivializationAt E (TangentSpace I) a).symmL ℝ p v)) c
  have d':=congrArg (fun A=>A v) d
  change (trivializationAt E (TangentSpace I) a).symmL ℝ p v =
    (mfderivWithin 𝓘(ℝ,E) I e.symm (range I) (e (e.symm x))) v at d'
  rw [e.right_inv hx,I.range_eq_univ] at d'
  change fderiv ℝ (g ∘ e.symm) x (S (S.symm v))=
    (mvfderiv I g p) (mfderivWithin 𝓘(ℝ,E) I e.symm univ x (S.symm v)) at h'
  rw [S.apply_symm_apply] at h'
  change fderiv ℝ (g ∘ e.symm) x v=_
  rw [h']
  exact (congrArg (fun w=>mvfderiv I g p w) d'.symm).trans c'.symm

set_option backward.isDefEq.respectTransparency false in
theorem true_transition_density [I.Boundaryless] (a b:M) (x:E)
    (hx:x∈(extChartAt I a).target) (hp:(extChartAt I a).symm x∈(extChartAt I b).source):
    let t:=(extChartAt I b) ∘ (extChartAt I a).symm
    chartGramDensity I a x=ENNReal.ofReal |(fderiv ℝ t x).det| * chartGramDensity I b (t x):=by
  intro t
  let p:=(extChartAt I a).symm x
  let T:=fderiv ℝ t x
  let A:=(trivializationAt E (TangentSpace I) a).symmL ℝ p
  let B:=(trivializationAt E (TangentSpace I) b).symmL ℝ p
  have hbase:p∈(trivializationAt E (TangentSpace I) b).baseSet:=by
    rw [TangentBundle.trivializationAt_baseSet,←extChartAt_source I b];exact hp
  have cols:B ∘L T=A:=by
    ext v
    dsimp only [T,t]
    rw [true_transition_derivative a b x hx hp]
    exact (trivializationAt E (TangentSpace I) b).symmL_continuousLinearMapAt (R:=ℝ) hbase (A v)
  have g:=gram_transition_factor T B
  rw [cols] at g
  rw [true_chart_density_frame a x hx,true_chart_density_frame b (t x) ((extChartAt I b).map_source hp)]
  change ENNReal.ofReal A.toLinearMap.normDet=ENNReal.ofReal |T.det| * 
    ENNReal.ofReal ((trivializationAt E (TangentSpace I) b).symmL ℝ ((extChartAt I b).symm ((extChartAt I b) p))).toLinearMap.normDet
  rw [(extChartAt I b).left_inv hp]
  exact g

#print axioms true_chart_density_frame
#print axioms true_transition_derivative
#print axioms true_transition_density
end KiwiLean.S0003
