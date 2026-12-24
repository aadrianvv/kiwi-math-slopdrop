import KiwiLean.P5d.ResidualTail

/-! A scalar CLT for every linear projection. The Gaussian comparison is
specified by the variance form, not by an additional convergence premise.
The scalar theorem also handles directions of variance zero. -/
namespace KiwiLean.P5d
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {d : ℕ}
    {X : Ω → ℕ → VectorD d} {Y : Ω' → VectorD d} {μ : Measure Ω} {ν : Measure Ω'}

def MatchingGaussian (X : Ω → ℕ → VectorD d) (μ : Measure Ω)
    (Y : Ω' → VectorD d) (ν : Measure Ω') : Prop :=
  ∀ L : VectorD d →L[ℝ] ℝ, HasLaw (fun ω ↦ L (Y ω))
    (gaussianReal 0 (variance (fun ω ↦ L (X ω 0)) μ).toNNReal) ν

theorem WalkIID.vector_memLp (h : WalkIID X μ) : MemLp (fun ω ↦ X ω 0) 2 μ := by
  have hs : MemLp (fun ω ↦ ∑ c : Fin d, ‖X ω 0 c‖) 2 μ :=
    memLp_finsetSum _ (fun c _ ↦ (h.finite c).norm)
  apply hs.mono' ((measurable_pi_apply 0).comp h.measurable).aestronglyMeasurable
  refine Filter.Eventually.of_forall (fun ω ↦ ?_)
  refine (pi_norm_le_iff_of_nonneg (sum_nonneg (fun _ _ ↦ norm_nonneg _))).mpr ?_
  exact fun c ↦ single_le_sum (fun i _ ↦ norm_nonneg (X ω 0 i)) (mem_univ c)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem WalkIID.vector_center (h : WalkIID X μ) : (∫ ω, X ω 0 ∂μ) = 0 := by
  have hi := h.vector_memLp.integrable (by norm_num)
  funext c
  let L : VectorD d →L[ℝ] ℝ := ContinuousLinearMap.proj c
  exact (L.integral_comp_comm hi).symm.trans (h.centered c)


private theorem scalar_char_limit (U : ℕ → Ω → ℝ) (T : Ω' → ℝ)
    (hi : iIndepFun U μ) (he : ∀ i, IdentDistrib (U i) (U 0) μ μ)
    (hm : MemLp (U 0) 2 μ) (hc : (∫ ω, U 0 ω ∂μ) = 0)
    (hg : HasLaw T (gaussianReal 0 (variance (U 0) μ).toNNReal) ν) :
    Tendsto (fun n : ℕ ↦
      (charFun (μ.map (fun ω ↦ (Real.sqrt n)⁻¹ * U 0 ω)) (1:ℝ))^n) atTop
      (𝓝 (charFun (ν.map T) (1:ℝ))) := by
  have hd := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P := μ) (P' := ν) (X := U) (Y := T) hg hm hi he
  refine (hd.tendsto_charFun (1:ℝ)).congr' (Eventually.of_forall (fun n ↦ ?_))
  change charFun (μ.map (fun ω ↦ (Real.sqrt n)⁻¹ *
      (∑ i ∈ range n, U i ω - n * ∫ v, U 0 v ∂μ))) (1:ℝ) = _
  rw [hc,mul_zero]
  simp only [sub_zero]
  rw [charFun_inv_sqrt_mul_sum hi he,charFun_map_mul_comp hm.aemeasurable]

private theorem projected_center (h : WalkIID X μ) (L : VectorD d →L[ℝ] ℝ) :
    (∫ ω, L (X ω 0) ∂μ) = 0 := by
  have hi := h.vector_memLp.integrable (by norm_num)
  exact (L.integral_comp_comm hi).trans ((congrArg L h.vector_center).trans (map_zero L))

omit [IsProbabilityMeasure μ] in
private theorem projected_independent (h : WalkIID X μ) (L : VectorD d →L[ℝ] ℝ) :
    iIndepFun (fun k ω ↦ L (X ω k)) μ := by
  let T : ℕ → VectorD d → ℝ := fun _ ↦ L
  have ht (i : ℕ) : Measurable (T i) := L.continuous.measurable
  exact h.independent.comp T ht

theorem WalkIID.projected_clt (h : WalkIID X μ)
    (hg : MatchingGaussian X μ Y ν) (L : VectorD d →L[ℝ] ℝ) :
    Tendsto (fun n : ℕ ↦
      (charFun (μ.map (fun ω ↦ (Real.sqrt n)⁻¹ * L (X ω 0))) (1:ℝ))^n) atTop
      (𝓝 (charFun (ν.map (fun ω ↦ L (Y ω))) (1:ℝ))) := by
  refine scalar_char_limit (μ := μ) (ν := ν) (fun i ω ↦ L (X ω i)) (fun ω ↦ L (Y ω))
    (projected_independent h L) ?_ ?_ (projected_center h L) (hg L)
  · intro i
    exact (h.identical i).symm.comp L.continuous.measurable
  · exact h.vector_memLp.continuousLinearMap_comp L

#print axioms WalkIID.vector_memLp
#print axioms WalkIID.projected_clt
end
end KiwiLean.P5d
