import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Analysis.Calculus.ContDiff.RCLike
/-! Genuine first-order distortion of the physical Riemannian metric in one ordinary
coordinate chart. Both points may move anywhere in the same fixed coordinate ball.
This is the local estimate needed to rebase the metric at a *moving* ball center;
mere continuity does not control its logarithmically magnified cover-time error.

The use of the Riemannian metric in local coordinates follows Mathlib's
`Topology/VectorBundle/Riemannian.lean` (Apache-2.0). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open scoped RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false in
private theorem coord_bilinear_read {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P Q:V→L[ℝ]V→L[ℝ]ℝ) (w:V) {b:ℝ} (hd:dist P Q≤b):
    |P w w-Q w w|≤b*‖w‖^2:=by
  let D:=P-Q
  have u:‖D‖≤b:=(dist_eq_norm P Q).symm.le.trans hd
  have a:= (D.le_opNorm w).trans (mul_le_mul_of_nonneg_right u (norm_nonneg w))
  have v:=((D w).le_opNorm w).trans (mul_le_mul_of_nonneg_right a (norm_nonneg w))
  simpa only [D,sub_apply,Real.norm_eq_abs,sq,mul_assoc] using v
open Bundle Set Metric Filter Manifold ContinuousLinearMap
open scoped Bundle NNReal Manifold ContDiff Topology RealInnerProductSpace

variable {E H M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I:ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 2 M]
    [smoothMetric:IsContMDiffRiemannianBundle I 1 E (fun (p:M)=>TangentSpace I p)]

set_option backward.isDefEq.respectTransparency false in
theorem true_chart_metric_oscillation (o:M) :
    let e:=extChartAt I o
    let A:(x:E)→E→L[ℝ]TangentSpace I (e.symm x):=fun x=>(trivializationAt E (TangentSpace I) o).symmL ℝ (e.symm x)
    ∃ (R:ℝ) (K:ℝ≥0), 0<R ∧ ball (e o) R⊆e.target ∧
      ∀x∈ball (e o) R,∀y∈ball (e o) R,∀ w:E,
        |‖A x w‖^2-‖A y w‖^2|≤(K:ℝ)*dist x y*‖w‖^2:=by
  intro e A
  obtain ⟨g,gs,read⟩:=smoothMetric.exists_contMDiff
  let G:M→(E→L[ℝ] E→L[ℝ]ℝ):=fun z:M=>inCoordinates E (TangentSpace I) (E→L[ℝ]ℝ)
    (fun p:M=>TangentSpace I p→L[ℝ]ℝ) o z o z (g z)
  have gs':ContMDiffAt I 𝓘(ℝ,E→L[ℝ]E→L[ℝ]ℝ) 1 G o:=
    (contMDiffAt_hom_bundle _).mp gs.contMDiffAt |>.2
  have inv:e.symm (e o)=o:=e.left_inv (mem_extChartAt_source o)
  have gs'':ContMDiffAt I 𝓘(ℝ,E→L[ℝ]E→L[ℝ]ℝ) 1 G (e.symm (e o)):=by rw [inv];exact gs'
  have et:e.target∈𝓝 (e o):=extChartAt_target_mem_nhds (I:=I) o
  have ds:ContMDiffAt 𝓘(ℝ,E) I 1 e.symm (e o):=
    ((contMDiffOn_extChartAt_symm o) _ (e.map_source (mem_extChartAt_source o))).contMDiffAt et
  obtain ⟨K,U,un,lip⟩:=(gs''.comp (e o) ds).contDiffAt.exists_lipschitzOnWith
  obtain ⟨R,rp,sub⟩:=Metric.mem_nhds_iff.mp (Filter.inter_mem et un)
  have value (x:E) (hx:x∈e.target) (w:E):G (e.symm x) w w=‖A x w‖^2:=by
    have pb:e.symm x∈(trivializationAt E (TangentSpace I) o).baseSet:=by
      rw [TangentBundle.trivializationAt_baseSet,←extChartAt_source I o];exact e.map_target hx
    rw [show G (e.symm x) w w=_ from inCoordinates_apply_eq₂ pb pb (Set.mem_univ _)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe,id_eq]
    rw [←(trivializationAt E (TangentSpace I) o).symmL_apply (R:=ℝ) pb w]
    change g (e.symm x) (A x w) (A x w)=‖A x w‖^2
    exact (read _ _ _).symm.trans (real_inner_self_eq_norm_sq _)
  refine ⟨R,K,rp,fun x hx=>(sub hx).1,?_⟩
  intro x hx y hy w
  have l:=lip.dist_le_mul x (sub hx).2 y (sub hy).2
  rw [←value x (sub hx).1,←value y (sub hy).1]
  exact coord_bilinear_read _ _ w l

#print axioms true_chart_metric_oscillation
end KiwiLean.S0003
