import KiwiLean.R403InvariantProductBound

/-! On a finite probability space, bounded vectors provide the needed
squared moduli and product canonically, through MemLp.toLp. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section

namespace KiwiLean.R403.Transfer.Action

variable {E X I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (a : Action E μ) (t : I → E) (s : J → E)

local notation "H" => Lp ℂ 2 μ

theorem memLp_sq_modulus (f : H) {A : ℝ} (hf : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ A) :
    MemLp (fun ω ↦ (‖f ω‖ : ℂ)^2) 2 μ := by
  have hm : Continuous (fun z : ℂ ↦ (‖z‖ : ℂ)^2) := by fun_prop
  refine MemLp.of_bound (hm.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)) (A^2) ?_
  filter_upwards [hf] with ω hb
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hb _

theorem memLp_bounded_product (f g : H) {A B : ℝ} (hA : 0 ≤ A)
    (hf : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ A) (hg : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ B) :
    MemLp (fun ω ↦ f ω * g ω) 2 μ := by
  refine MemLp.of_bound ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g)) (A * B) ?_
  filter_upwards [hf, hg] with ω h₁ h₂
  rw [norm_mul]
  exact mul_le_mul h₁ h₂ (norm_nonneg _) hA

theorem bounded_invariant_product_norm {f g : H} {y z : E} {A B : ℝ}
    (hA : 0 ≤ A)
    (fb : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ A) (gb : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ B)
    (hf : f ∈ normalSpace a t y) (hg : g ∈ normalSpace a s z) :
    let m := (memLp_sq_modulus f fb).toLp _
    let n := (memLp_sq_modulus g gb).toLp _
    let p := (memLp_bounded_product f g hA fb gb).toLp _
    (RCLike.ofReal ‖p‖ : ℂ)^2 =
       ⟪(normalSpace a (Sum.elim t s) 0).starProjection m,
         (normalSpace a (Sum.elim t s) 0).starProjection n⟫ := by
  dsimp only
  exact invariant_product_norm a t s hf hg
    (memLp_sq_modulus f fb).coeFn_toLp (memLp_sq_modulus g gb).coeFn_toLp
    (memLp_bounded_product f g hA fb gb).coeFn_toLp

#print axioms bounded_invariant_product_norm

end KiwiLean.R403.Transfer.Action
