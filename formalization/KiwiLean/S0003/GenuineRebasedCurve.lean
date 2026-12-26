/-
The segment-length comparison below adapts the method of Sébastien Gouëzel,
Mathlib.Geometry.Manifold.Riemannian.Basic (copyright 2025, Apache-2.0),
from its one-point local version to all pairs in an explicitly specified
convex chart and a prescribed norm bound.
-/
import KiwiLean.S0003.GenuineRiemannianChart
/-! True arbitrary-coordinate parametrizations, including affine moving frames; use the actual physical path law of length, not an asserted near-isometry. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I:ModelWithCorners ℝ E H} [PseudoMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M] [IsRiemannianManifold I M]

omit [IsManifold I 1 M] in
set_option backward.isDefEq.respectTransparency false in
theorem actual_smooth_param_lipschitz {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f:V→M) {U:Set V} (cu:Convex ℝ U) {K:ℝ≥0}
    (smf:∀x∈U,ContMDiffAt 𝓘(ℝ,V) I 1 f x)
    (bound:∀x∈U,‖mfderiv 𝓘(ℝ,V) I f x‖ₑ≤(K:ℝ≥0∞)):
    LipschitzOnWith K f U :=by
  intro x hx y hy
  let η:=ContinuousAffineMap.lineMap (R:=ℝ) x y
  let γ:ℝ→M:=f ∘ η
  have inside:MapsTo η (Icc 0 1) U:=by
    change Icc (0:ℝ) 1⊆⇑η ⁻¹' U
    simp only [←image_subset_iff,ContinuousAffineMap.coe_lineMap_eq,←segment_eq_image_lineMap,η]
    exact cu.segment_subset hx hy
  have smooth:ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,V) 1 η (Icc 0 1):=by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have ge:riemannianEDist I (f x) (f y)≤pathELength I γ 0 1:=by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (show ContMDiffOn 𝓘(ℝ,V) I 1 f U from fun x hx=>(smf x hx).contMDiffWithinAt).comp smooth inside
    · simp [γ,η,ContinuousAffineMap.coe_lineMap_eq]
    · simp [γ,η,ContinuousAffineMap.coe_lineMap_eq]
  rw [IsRiemannianManifold.out (I:=I)]
  apply ge.trans
  rw [←lintegral_fderiv_lineMap_eq_edist,pathELength_eq_lintegral_mfderivWithin_Icc,
    ←lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' measurableSet_Icc (fun t ht=>?_)
  have chain:mfderivWithin 𝓘(ℝ,ℝ) I γ (Icc 0 1) t =
      (mfderiv 𝓘(ℝ,V) I f (η t)) ∘L
        (mfderivWithin 𝓘(ℝ,ℝ) 𝓘(ℝ,V) η (Icc 0 1) t):=by
    apply mfderiv_comp_mfderivWithin
    · exact (smf _ (inside ht)).mdifferentiableAt one_ne_zero
    · exact smooth.mdifferentiableOn one_ne_zero t ht
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have v:mfderivWithin 𝓘(ℝ,ℝ) I γ (Icc 0 1) t 1 =
      (mfderiv 𝓘(ℝ,V) I f (η t))
        (mfderivWithin 𝓘(ℝ,ℝ) 𝓘(ℝ,V) η (Icc 0 1) t 1):=congr($chain 1)
  rw [v]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · exact bound (η t) (inside ht)
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl

#print axioms actual_smooth_param_lipschitz
end KiwiLean.S0003
