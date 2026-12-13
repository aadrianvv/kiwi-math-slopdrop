import KiwiLean.P4a.KernelRows

/-! The real L² operator defined by a square-integrable measurable kernel. -/
namespace KiwiLean.P4a
open Set MeasureTheory Filter
open scoped RealInnerProductSpace
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {k : S × S → ℝ}

private def rowLin (hk : MemLp k 2 (μ.prod μ)) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (kernelRow_mem hk f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(kernelRow_mem hk (f+g)).coeFn_toLp,
      Lp.coeFn_add ((kernelRow_mem hk f).toLp _) ((kernelRow_mem hk g).toLp _),
      (kernelRow_mem hk f).coeFn_toLp,(kernelRow_mem hk g).coeFn_toLp,
      kernelOp_integrable hk f,kernelOp_integrable hk g] with x h₀ h₁ h₂ h₃ hf hg
    rw [h₀,h₁,Pi.add_apply,h₂,h₃,kernelRow,kernelRow,kernelRow,← integral_add hf hg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with y hy
    rw [hy,Pi.add_apply,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(kernelRow_mem hk (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((kernelRow_mem hk f).toLp _),(kernelRow_mem hk f).coeFn_toLp]
      with x h₀ h₁ h₂
    rw [RingHom.id_apply,h₀,h₁,Pi.smul_apply,h₂,kernelRow,kernelRow,smul_eq_mul,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with y hy
    rw [hy,Pi.smul_apply,smul_eq_mul,mul_left_comm]

open scoped Classical in
def kernelOp (μ : Measure S) [IsFiniteMeasure μ] (k : S × S → ℝ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  if hk : MemLp k 2 (μ.prod μ) then
    (rowLin hk).mkContinuous ‖hk.toLp k‖ (kernelRow_norm hk)
  else 0

theorem kernelOp_apply (hk : MemLp k 2 (μ.prod μ)) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, kernelOp μ k f x = ∫ y, k (x,y) * f y ∂μ := by
  rw [kernelOp,dite_eq_left hk]
  exact (kernelRow_mem hk f).coeFn_toLp

theorem kernelOp_bound (hk : MemLp k 2 (μ.prod μ)) : ‖kernelOp μ k‖ ≤ ‖hk.toLp k‖ := by
  rw [kernelOp,dite_eq_left hk]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

theorem kernelOp_congr {l : S × S → ℝ} (hk : MemLp k 2 (μ.prod μ))
    (h : k =ᵐ[μ.prod μ] l) : kernelOp μ k = kernelOp μ l := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [kernelOp_apply hk f,kernelOp_apply (hk.ae_eq h) f,
    Measure.ae_ae_of_ae_prod h] with x hx hy he
  rw [hx,hy]
  exact integral_congr_ae (Filter.EventuallyEq.mul he EventuallyEq.rfl)

theorem kernelOp_positive (hk : MemLp k 2 (μ.prod μ)) (hp : ∀ᵐ z ∂μ.prod μ, 0 < k z)
    (f : Lp ℝ 2 μ) (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hne : f ≠ 0) :
    ∀ᵐ x ∂μ, 0 < kernelOp μ k f x := by
  filter_upwards [kernelOp_apply hk f,kernelOp_integrable hk f,Measure.ae_ae_of_ae_prod hp]
    with x hx hi hp'
  rw [hx]
  have hn : 0 ≤ᵐ[μ] (fun y ↦ k (x,y) * f y) :=
    (hp'.and hf).mono fun _ h ↦ mul_nonneg h.1.le h.2
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
  apply hne
  apply Lp.ext
  filter_upwards [hz,hp',Lp.coeFn_zero ℝ 2 μ] with y h h' hy
  rw [hy]
  exact (mul_eq_zero.mp h).resolve_left h'.ne'

#print axioms kernelOp_apply
#print axioms kernelOp_bound
#print axioms kernelOp_congr
#print axioms kernelOp_positive
end
end KiwiLean.P4a
