import KiwiLean.P4a.KernelLinear
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Compactness without any separability hypothesis. The preimage of
compact operators under the kernel map is a closed subspace. Rectangular
indicators give rank-one maps and their orthogonal complement vanishes. -/
namespace KiwiLean.P4a
open Set MeasureTheory Filter MeasurableSpace InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]

private theorem rectangles_total (k : Lp ℝ 2 (μ.prod μ))
    (h : ∀ s t : Set S, MeasurableSet s → MeasurableSet t →
      (∫ z in s ×ˢ t, k z ∂μ.prod μ) = 0) : k = 0 := by
  have hi := (Lp.memLp k).integrable (show 1 ≤ (2:ENNReal) by norm_num)
  have he : (∫ z, k z ∂μ.prod μ) = 0 := by
    simpa only [univ_prod_univ,setIntegral_univ] using h _ _ .univ .univ
  suffices hh : ∀ s : Set (S × S), MeasurableSet s → (∫ z in s, k z ∂μ.prod μ) = 0 by
    exact Lp.eq_zero_iff_ae_eq_zero.mpr
      (hi.ae_eq_zero_of_forall_setIntegral_eq_zero (fun s hs _ ↦ hh s hs))
  intro s hs
  induction s, hs using induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic s hs =>
    obtain ⟨s,hs,t,ht,rfl⟩ := hs
    exact h s t hs ht
  | compl s hs ih => rw [setIntegral_compl hs hi,he,ih,sub_zero]
  | iUnion f hd hm ih => simp only [integral_iUnion hm hd hi.integrableOn,ih,tsum_zero]

private theorem rect_rank {s t : Set S} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    kernelLift μ (indicatorConstLp 2 (hs.prod ht) (measure_ne_top _ _) (1:ℝ)) =
      rankOne ℝ (indicatorConstLp 2 hs (measure_ne_top _ _) (1:ℝ))
        (indicatorConstLp 2 ht (measure_ne_top _ _) (1:ℝ)) := by
  let k := indicatorConstLp 2 (hs.prod ht) (measure_ne_top (μ.prod μ) _) (1:ℝ)
  let a := indicatorConstLp 2 hs (measure_ne_top μ _) (1:ℝ)
  apply ContinuousLinearMap.ext
  intro f
  rw [rankOne_apply,L2.inner_indicatorConstLp_one]
  change kernelOp μ k f = (∫ y in t, f y ∂μ) • a
  apply Lp.ext
  filter_upwards [kernelOp_apply (Lp.memLp k) f,
    Measure.ae_ae_of_ae_prod (indicatorConstLp_coeFn (μ := μ.prod μ) (p := 2)
      (hs := hs.prod ht) (hμs := measure_ne_top _ _) (c := (1:ℝ))),
    Lp.coeFn_smul (∫ y in t, f y ∂μ) a,
    indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hs) (hμs := measure_ne_top _ _)
      (c := (1:ℝ))] with x hx hxk he hxa
  rw [hx,he,Pi.smul_apply,smul_eq_mul]
  change a x = _ at hxa
  rw [hxa,← integral_indicator ht,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hxk] with y hy
  change k (x,y) = _ at hy
  rw [hy]
  by_cases hx' : x ∈ s <;> by_cases hy' : y ∈ t <;> simp [hx',hy']

theorem kernelOp_compact {k : S × S → ℝ} (hk : MemLp k 2 (μ.prod μ)) :
    IsCompactOperator (kernelOp μ k) := by
  let K := compactOperator (RingHom.id ℝ) (Lp ℝ 2 μ) (Lp ℝ 2 μ)
  let V := K.comap (kernelLift μ).toLinearMap
  have hK : IsClosed (K : Set (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) :=
    isClosed_setOfPred_isCompactOperator
  have hc : IsClosed (V : Set (Lp ℝ 2 (μ.prod μ))) := hK.preimage (kernelLift μ).continuous
  let _ : CompleteSpace V := hc.completeSpace_coe
  have ht : V = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro w hw
    apply rectangles_total
    intro s t hs ht
    rw [← L2.inner_indicatorConstLp_one (hs.prod ht) (measure_ne_top _ _)]
    apply (V.mem_orthogonal w).mp hw
    change IsCompactOperator (kernelLift μ _)
    rw [rect_rank hs ht,rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℝ (indicatorConstLp 2 hs
        (measure_ne_top μ _) (1:ℝ)))).comp_clm
      (innerSL ℝ (indicatorConstLp 2 ht (measure_ne_top μ _) (1:ℝ)))
  rw [← kernelLift_apply hk]
  change hk.toLp k ∈ V
  rw [ht]
  exact Submodule.mem_top

#print axioms kernelOp_compact
end
end KiwiLean.P4a
