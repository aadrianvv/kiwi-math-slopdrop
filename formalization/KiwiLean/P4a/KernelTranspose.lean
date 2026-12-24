import KiwiLean.P4a.KernelCompact

/-! The transpose is another positive compact operator, with the
adjoint identity verified directly at the level of matrix coefficients. -/
namespace KiwiLean.P4a
open Set MeasureTheory Measure Filter
open scoped RealInnerProductSpace
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {k : S × S → ℝ}

theorem kernelOp_transpose (hk : MemLp k 2 (μ.prod μ)) (x y : Lp ℝ 2 μ) :
    ⟪kernelOp μ (k ∘ Prod.swap) y,x⟫ = ⟪y,kernelOp μ k x⟫ := by
  have ht : MemLp (k ∘ Prod.swap) 2 (μ.prod μ) := hk.comp_measurePreserving measurePreserving_swap
  rw [real_inner_comm,kernelOp_pair ht,kernelOp_pair hk,
    ← integral_prod_swap (fun p ↦ k p * (y p.1 * x p.2))]
  apply integral_congr_ae
  exact ae_of_all _ fun p ↦ congrArg (k p.swap * ·) (mul_comm _ _)

theorem kernelOp_dual (hk : MemLp k 2 (μ.prod μ)) (hp : ∀ᵐ z ∂μ.prod μ, 0 < k z) :
    ∃ U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, IsCompactOperator U ∧
      (∀ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ f x) → f ≠ 0 → ∀ᵐ x ∂μ, 0 < U f x) ∧
      ∀ x y, ⟪U y,x⟫ = ⟪y,kernelOp μ k x⟫ := by
  have ht : MemLp (k ∘ Prod.swap) 2 (μ.prod μ) := hk.comp_measurePreserving measurePreserving_swap
  have hv : ∀ᵐ z ∂μ.prod μ, 0 < k z.swap := measurePreserving_swap.quasiMeasurePreserving.ae hp
  exact ⟨_,kernelOp_compact ht,kernelOp_positive ht hv,kernelOp_transpose hk⟩

#print axioms kernelOp_dual
end
end KiwiLean.P4a
