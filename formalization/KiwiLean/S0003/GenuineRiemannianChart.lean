/-
The segment-length comparison below adapts the method of Sébastien Gouëzel,
Mathlib.Geometry.Manifold.Riemannian.Basic (copyright 2025, Apache-2.0),
from its one-point local version to all pairs in an explicitly specified
convex chart and a prescribed norm bound.
-/
import Mathlib.Geometry.Manifold.Riemannian.Basic
/-! Genuine inverse Riemannian chart distortion. One bound for the
actual chart differential both controls relative distances and gives the
correct squared cost for pulled-back Dirichlet-energy densities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I:ModelWithCorners ℝ E H} [PseudoMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M] [IsRiemannianManifold I M]

set_option backward.isDefEq.respectTransparency false in
theorem true_chart_geodesic_lipschitz (o:M) {U:Set E} (cu:Convex ℝ U)
    (dom:U⊆(extChartAt I o).target) {K:ℝ≥0}
    (bound:∀x∈U,‖mfderivWithin 𝓘(ℝ,E) I (extChartAt I o).symm (range I) x‖ₑ≤(K:ℝ≥0∞)):
    LipschitzOnWith K (extChartAt I o).symm U :=by
  intro x hx y hy
  let η:=ContinuousAffineMap.lineMap (R:=ℝ) x y
  let γ:ℝ→M:=(extChartAt I o).symm ∘ η
  have inside:MapsTo η (Icc 0 1) U:=by
    change Icc (0:ℝ) 1⊆⇑η ⁻¹' U
    simp only [←image_subset_iff,ContinuousAffineMap.coe_lineMap_eq,←segment_eq_image_lineMap,η]
    exact cu.segment_subset hx hy
  have target:MapsTo η (Icc 0 1) (extChartAt I o).target:=inside.mono_right dom
  have smooth:ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 η (Icc 0 1):=by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have ge:riemannianEDist I ((extChartAt I o).symm x) ((extChartAt I o).symm y)≤pathELength I γ 0 1:=by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm o).comp smooth target
    · simp [γ,η,ContinuousAffineMap.coe_lineMap_eq]
    · simp [γ,η,ContinuousAffineMap.coe_lineMap_eq]
  rw [IsRiemannianManifold.out (I:=I)]
  apply ge.trans
  rw [←lintegral_fderiv_lineMap_eq_edist,pathELength_eq_lintegral_mfderivWithin_Icc,
    ←lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' measurableSet_Icc (fun t ht=>?_)
  have chain:mfderivWithin 𝓘(ℝ,ℝ) I γ (Icc 0 1) t =
      (mfderivWithin 𝓘(ℝ,E) I (extChartAt I o).symm (range I) (η t)) ∘L
        (mfderivWithin 𝓘(ℝ,ℝ) 𝓘(ℝ,E) η (Icc 0 1) t):=by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (target ht)
    · exact smooth.mdifferentiableOn one_ne_zero t ht
    · exact target.mono_right (extChartAt_target_subset_range o)
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have v:mfderivWithin 𝓘(ℝ,ℝ) I γ (Icc 0 1) t 1 =
      (mfderivWithin 𝓘(ℝ,E) I (extChartAt I o).symm (range I) (η t))
        (mfderivWithin 𝓘(ℝ,ℝ) 𝓘(ℝ,E) η (Icc 0 1) t 1):=congr($chain 1)
  rw [v]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · exact bound (η t) (inside ht)
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl

#print axioms true_chart_geodesic_lipschitz
end KiwiLean.S0003
