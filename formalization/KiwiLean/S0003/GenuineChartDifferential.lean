import Mathlib.Geometry.Manifold.Riemannian.Basic
/-! Read the actual Riemannian differential of an observable in
boundaryless physical coordinates. No Dirichlet-energy comparison is
assumed: the only distortion input is the actual inverse-chart operator
norm at that point. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter Manifold
open scoped Bundle Manifold Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I:ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M]

set_option backward.isDefEq.respectTransparency false in
theorem true_chart_dirichlet_density (o:M) (f:M→ℝ) (x:E) (hx:x∈(extChartAt I o).target)
    (openAt:range I∈𝓝 x) (df:MDifferentiableAt I 𝓘(ℝ,ℝ) f ((extChartAt I o).symm x))
    {K:ℝ} (kk:0≤K) (bound:‖mfderivWithin 𝓘(ℝ,E) I (extChartAt I o).symm (range I) x‖≤K):
    ‖fderiv ℝ (f∘(extChartAt I o).symm) x‖^2 ≤
      K^2*‖mvfderiv I f ((extChartAt I o).symm x)‖^2 :=by
  let T:=NormedSpace.fromTangentSpace (𝕜:=ℝ) x
  let A:=mfderivWithin 𝓘(ℝ,E) I (extChartAt I o).symm (range I) x
  let D:=mvfderiv I f ((extChartAt I o).symm x)
  have uq:UniqueMDiffWithinAt 𝓘(ℝ,E) (range I) x:=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffWithinAt_of_mem_nhds openAt)
  have chain:=mvfderiv_comp_mfderivWithin x df (mdifferentiableWithinAt_extChartAt_symm hx) uq
  rw [mvfderivWithin_eq_fderivWithin,fderivWithin_of_mem_nhds openAt] at chain
  have one:‖fderiv ℝ (f∘(extChartAt I o).symm) x‖≤K*‖D‖:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg kk D.opNorm_nonneg)
    intro v
    have read:=congrArg (fun L=>L (T.symm v)) chain
    change fderiv ℝ (f∘(extChartAt I o).symm) x (T (T.symm v)) = D (A (T.symm v)) at read
    rw [T.apply_symm_apply] at read
    rw [read]
    have a1:=A.le_opNorm (T.symm v)
    have iso:‖T.symm v‖=‖v‖:=rfl
    rw [iso] at a1
    have a2:=a1.trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
    exact (D.le_opNorm (A (T.symm v))).trans
      ((mul_le_mul_of_nonneg_left a2 D.opNorm_nonneg).trans_eq (by ring))
  simpa only [mul_pow] using (sq_le_sq₀ (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg kk D.opNorm_nonneg)).mpr one

#print axioms true_chart_dirichlet_density
end KiwiLean.S0003
