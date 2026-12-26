import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Semicontinuity.Basic
/-! The squared norm of the actual manifold covector of a C¹ function is
Borel. A strict operator-norm inequality is witnessed by a single tangent
vector; extend that vector, not a maximizing frame, to nearby fibers.
Consequently any integrable majorant in the physical energy domain can be
tightened to the actual gradient density. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter MeasureTheory Manifold
open scoped Bundle Manifold ContDiff Topology RealInnerProductSpace
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I:ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
theorem true_covector_norm_lsc {f:M→ℝ} (hf:ContMDiff I 𝓘(ℝ,ℝ) 1 f):
    LowerSemicontinuous (fun x:M=>‖mvfderiv I f x‖):=by
  intro o b bo
  by_cases bn:b<0
  · exact Eventually.of_forall (fun _=>bn.trans_le (ContinuousLinearMap.opNorm_nonneg _))
  have bn':0≤b:=le_of_not_gt bn
  obtain ⟨v,hv⟩:∃ v:TangentSpace I o,b*‖v‖<‖mvfderiv I f o v‖:=by
    by_contra! h
    exact bo.not_ge ((mvfderiv I f o).opNorm_le_bound bn' h)
  let e:=trivializationAt E (TangentSpace I) o
  have eb:o∈e.baseSet:=FiberBundle.mem_baseSet_trivializationAt' o
  let w:=e.continuousLinearMapAt ℝ o v
  let W:=fun y:M=>e.symmL ℝ y w
  have wo:W o=v:=e.symmL_continuousLinearMapAt eb v
  have wc:ContinuousAt (fun y:M=>(⟨y,W y⟩:TangentBundle I M)) o:=by
    apply (e.continuousAt_symm_prodMk_left (v:=w) eb).congr
    filter_upwards [e.open_baseSet.mem_nhds eb] with y hy
    exact (by rw [show W y=e.symm y w from e.symmL_apply hy w,e.mk_symm hy])
  have sqc:ContinuousAt (fun y:M=>‖W y‖^2) o:=by
    simpa only [real_inner_self_eq_norm_sq] using (wc.inner_bundle wc)
  have nc:ContinuousAt (fun y:M=>‖W y‖) o:=by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using sqc.sqrt
  have dc:Continuous (fun z:TangentBundle I M=>mvfderiv I f z.1 z.2):=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ) (n:=0)).continuous.comp
      (hf.continuous_tangentMap le_rfl)
  have ev:∀ᶠ y in 𝓝 o,b*‖W y‖<‖mvfderiv I f y (W y)‖:=
    (continuousAt_const.mul nc).eventually_lt ((dc.continuousAt.comp wc).norm) (by
      change b*‖W o‖<‖mvfderiv I f o (W o)‖
      simpa only [wo] using hv)
  filter_upwards [ev] with x hx
  by_contra! bad
  exact hx.not_ge (((mvfderiv I f x).le_opNorm _).trans (mul_le_mul_of_nonneg_right bad (norm_nonneg _)))

theorem true_covector_density_integrable [MeasurableSpace M] [OpensMeasurableSpace M]
    (ν:Measure M) {f h:M→ℝ} (hf:ContMDiff I 𝓘(ℝ,ℝ) 1 f)
    (hi:Integrable h ν) (maj:∀x,‖mvfderiv I f x‖^2≤h x):
    Integrable (fun x:M=>‖mvfderiv I f x‖^2) ν:=by
  apply hi.mono' (((true_covector_norm_lsc hf).measurable.pow_const 2).aestronglyMeasurable)
  exact Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact maj x)

#print axioms true_covector_norm_lsc
#print axioms true_covector_density_integrable
end KiwiLean.S0003
