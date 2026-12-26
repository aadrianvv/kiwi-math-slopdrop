/-
The chain-rule/length calculation adapts that of Sébastien Gouëzel in
Mathlib.Geometry.Manifold.Riemannian.Basic (copyright 2025, Apache-2.0).
-/
import Mathlib.Geometry.Manifold.Riemannian.Basic
/-! Read any ambient smooth Euclidean-valued test along a physical curve
contained in the bounded-differential region. The comparison uses actual
Riemannian path energy; no Lipschitz hypothesis is imposed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I:ModelWithCorners ℝ E H} [PseudoMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [IsManifold I 1 M] in
set_option backward.isDefEq.respectTransparency false in
theorem curve_reads_metric (f:M→V) {U:Set M} {K:ℝ≥0}
    (smooth:∀x∈U,ContMDiffAt I 𝓘(ℝ,V) 1 f x)
    (bound:∀x∈U,‖mfderiv I 𝓘(ℝ,V) f x‖ₑ≤(K:ℝ≥0∞))
    (γ:ℝ→M) (sm:ContMDiffOn 𝓘(ℝ,ℝ) I 1 γ (Icc 0 1)) (inside:MapsTo γ (Icc 0 1) U):
    edist (f (γ 0)) (f (γ 1))≤(K:ℝ≥0∞)*pathELength I γ 0 1:=by
  let η:=f∘γ
  have smf:ContMDiffOn I 𝓘(ℝ,V) 1 f U:=fun x hx=>(smooth x hx).contMDiffWithinAt
  have se:ContDiffOn ℝ 1 η (Icc 0 1):=contMDiffOn_iff_contDiffOn.mp (smf.comp sm inside)
  calc
    _ = ‖η 1-η 0‖ₑ:=by rw [edist_comm,edist_eq_enorm_sub];rfl
    _ ≤ ∫⁻t in Icc (0:ℝ) 1,‖derivWithin η (Icc 0 1) t‖ₑ:=
      enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc se zero_le_one
    _ = ∫⁻t in Icc (0:ℝ) 1,‖mfderivWithin 𝓘(ℝ,ℝ) 𝓘(ℝ,V) η (Icc 0 1) t 1‖ₑ:=by
      simp_rw [←fderivWithin_derivWithin,mfderivWithin_eq_fderivWithin]
      rfl
    _ ≤ ∫⁻t in Icc (0:ℝ) 1,(K:ℝ≥0∞)*‖mfderivWithin 𝓘(ℝ,ℝ) I γ (Icc 0 1) t 1‖ₑ:=by
      apply setLIntegral_mono' measurableSet_Icc (fun t ht=>?_)
      have ch:mfderivWithin 𝓘(ℝ,ℝ) 𝓘(ℝ,V) η (Icc 0 1) t =
          (mfderiv I 𝓘(ℝ,V) f (γ t)) ∘L (mfderivWithin 𝓘(ℝ,ℝ) I γ (Icc 0 1) t):=by
        apply mfderiv_comp_mfderivWithin
        · exact (smooth _ (inside ht)).mdifferentiableAt one_ne_zero
        · exact sm.mdifferentiableOn one_ne_zero t ht
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc zero_lt_one t ht
      have cv:mfderivWithin 𝓘(ℝ,ℝ) 𝓘(ℝ,V) η (Icc 0 1) t 1 =
          (mfderiv I 𝓘(ℝ,V) f (γ t)) (mfderivWithin 𝓘(ℝ,ℝ) I γ (Icc 0 1) t 1):=congr($ch 1)
      rw [cv]
      exact (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul_left (bound _ (inside ht)) _)
    _ = _:=by rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,pathELength_eq_lintegral_mfderivWithin_Icc]

#print axioms curve_reads_metric
end KiwiLean.S0003
