import KiwiLean.P4a.L2Kernel

/-! Continuity in the kernel and tensor representation of matrix coefficients. -/
namespace KiwiLean.P4a
open Set MeasureTheory Filter
open scoped RealInnerProductSpace
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]

private def kernelLin (μ : Measure S) [IsFiniteMeasure μ] :
    Lp ℝ 2 (μ.prod μ) →ₗ[ℝ] (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) where
  toFun k := kernelOp μ k
  map_add' k l := by
    apply ContinuousLinearMap.ext
    intro f
    rw [add_apply]
    apply Lp.ext
    filter_upwards [kernelOp_apply (Lp.memLp (k+l)) f,
      Lp.coeFn_add (kernelOp μ k f) (kernelOp μ l f),
      kernelOp_apply (Lp.memLp k) f,kernelOp_apply (Lp.memLp l) f,
      kernelOp_integrable (Lp.memLp k) f,kernelOp_integrable (Lp.memLp l) f,
      Measure.ae_ae_of_ae_prod (Lp.coeFn_add k l)] with x he h h₁ h₂ hi hj ha
    rw [he,h,Pi.add_apply,h₁,h₂,← integral_add hi hj]
    apply integral_congr_ae
    filter_upwards [ha] with y hy
    rw [hy,Pi.add_apply,add_mul]
  map_smul' c k := by
    apply ContinuousLinearMap.ext
    intro f
    rw [RingHom.id_apply,smul_apply]
    apply Lp.ext
    filter_upwards [kernelOp_apply (Lp.memLp (c • k)) f,
      Lp.coeFn_smul c (kernelOp μ k f),kernelOp_apply (Lp.memLp k) f,
      Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c k)] with x he h h₁ ha
    rw [he,h,Pi.smul_apply,h₁,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ha] with y hy
    rw [hy,Pi.smul_apply,smul_eq_mul,mul_assoc]

def kernelLift (μ : Measure S) [IsFiniteMeasure μ] :
    Lp ℝ 2 (μ.prod μ) →L[ℝ] (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :=
  (kernelLin μ).mkContinuous 1 fun k ↦ by
    rw [one_mul]
    have h := kernelOp_bound (Lp.memLp k)
    rw [Lp.toLp_coeFn] at h
    exact h

theorem kernelLift_apply {k : S × S → ℝ} (hk : MemLp k 2 (μ.prod μ)) :
    kernelLift μ (hk.toLp k) = kernelOp μ k :=
  (kernelOp_congr hk hk.coeFn_toLp.symm).symm

theorem tensor_integrable {k : S × S → ℝ} (hk : MemLp k 2 (μ.prod μ)) (f g : Lp ℝ 2 μ) :
    Integrable (fun p ↦ k p * (g p.1 * f p.2)) (μ.prod μ) := by
  have ht : MemLp (fun p ↦ g p.1 * f p.2) 2 (μ.prod μ) := by
    have hm := (((Lp.memLp g).comp_fst μ).aestronglyMeasurable.mul
      ((Lp.memLp f).comp_snd μ).aestronglyMeasurable)
    refine (memLp_two_iff_integrable_sq hm).mpr ?_
    simp only [Pi.mul_apply,mul_pow]
    exact (Lp.memLp g).integrable_sq.mul_prod (Lp.memLp f).integrable_sq
  exact hk.integrable_mul ht

theorem kernelOp_pair {k : S × S → ℝ} (hk : MemLp k 2 (μ.prod μ)) (f g : Lp ℝ 2 μ) :
    ⟪g,kernelOp μ k f⟫ = ∫ p, k p * (g p.1 * f p.2) ∂μ.prod μ := by
  rw [inner_rows,integral_prod _ (tensor_integrable hk f g)]
  apply integral_congr_ae
  filter_upwards [kernelOp_apply hk f] with x hx
  rw [hx,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_left_comm _ _ _)

#print axioms kernelLift_apply
#print axioms kernelOp_pair
end
end KiwiLean.P4a
