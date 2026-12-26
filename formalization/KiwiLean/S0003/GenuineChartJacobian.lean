import KiwiLean.S0003.MetricChartJacobian
import Mathlib.Geometry.Manifold.Riemannian.Basic
/-! Genuine physical Riemannian Jacobian of an inverse chart: the Gram
Jacobian of its differential in the Euclidean source and Riemannian
tangent metric obeys the sharp two distortion powers, without any
coordinate determinant or volume-density estimate as an assumption. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I:ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M]

def chartVolumeDifferential (I:ModelWithCorners ℝ E H) [RiemannianBundle (fun (x:M)=>TangentSpace I x)]
    (o:M) (x:E): E→L[ℝ]TangentSpace I ((extChartAt I o).symm x):=
  (mfderivWithin 𝓘(ℝ,E) I (extChartAt I o).symm (range I) x) ∘L
    (NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm.toContinuousLinearMap

set_option backward.isDefEq.respectTransparency false in
theorem true_chart_jacobian_bounds (o:M) (x:E) (hx:x∈(extChartAt I o).target)
    {K L:ℝ≥0} (fwd:‖mfderivWithin 𝓘(ℝ,E) I (extChartAt I o).symm (range I) x‖₊≤K)
    (back:‖mfderiv I 𝓘(ℝ,E) (extChartAt I o) ((extChartAt I o).symm x)‖₊≤L):
    let J:=ENNReal.ofReal (chartVolumeDifferential I o x).toLinearMap.normDet
    J≤(K:ℝ≥0∞)^(Module.finrank ℝ E) ∧ 1≤(L:ℝ≥0∞)^(Module.finrank ℝ E)*J:=by
  let T:=NormedSpace.fromTangentSpace (𝕜:=ℝ) x
  let D:=mfderivWithin 𝓘(ℝ,E) I (extChartAt I o).symm (range I) x
  let G:=mfderiv I 𝓘(ℝ,E) (extChartAt I o) ((extChartAt I o).symm x)
  let A:=chartVolumeDifferential I o x
  let B:=T.toContinuousLinearMap ∘L G
  have inv:Function.LeftInverse B A:=by
    intro v
    have H:=congrArg (fun f=>f (T.symm v)) (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hx)
    change G (D (T.symm v))=T.symm v at H
    change T (G (D (T.symm v)))=v
    rw [H,T.apply_symm_apply]
  have aa:‖A‖₊≤K:=by
    have H:‖A‖≤(K:ℝ):=by
      apply A.opNorm_le_bound K.coe_nonneg
      intro v
      change ‖D (T.symm v)‖ ≤ (K:ℝ)*‖v‖
      have hh:‖T.symm v‖=‖v‖:=rfl
      exact (D.le_opNorm _).trans (by rw [hh];exact mul_le_mul_of_nonneg_right (show ‖D‖≤(K:ℝ) from fwd) (norm_nonneg _))
    exact H
  have bb:‖B‖₊≤L:=by
    have H:‖B‖≤(L:ℝ):=by
      apply B.opNorm_le_bound L.coe_nonneg
      intro v
      change ‖G v‖ ≤ (L:ℝ)*‖v‖
      exact (G.le_opNorm _).trans (mul_le_mul_of_nonneg_right (show ‖G‖≤(L:ℝ) from back) (norm_nonneg _))
    exact H
  exact differential_jacobian_bounds A B inv aa bb

#print axioms true_chart_jacobian_bounds
end KiwiLean.S0003
