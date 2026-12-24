import KiwiLean.R403InvariantPairing

/-! Pairing squared moduli of two transverse eigenvectors. L² membership of
the squares and the product is explicitly required, as used first on the
bounded packet vectors in the manuscript. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section

namespace KiwiLean.R403.Transfer.Action

variable {E X I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    (a : Action E μ) (t : I → E) (s : J → E)

local notation "H" => Lp ℂ 2 μ

theorem modulus_mem_invariants {f m : H} {g : E} (hf : f ∈ normalSpace a t g)
    (hm : ∀ᵐ ω ∂μ, m ω = (‖f ω‖ : ℂ)^2) :
    m ∈ normalSpace a t 0 := by
  apply (normalSpace_iff a t 0 m).mpr
  intro i
  filter_upwards [hm, (a.preserving (t i)).quasiMeasurePreserving.ae_eq_comp hm,
    (normalSpace_iff a t g f).mp hf i] with ω hm₁ hm₂ he
  change m (a.τ (t i) ω) = (‖f (a.τ (t i) ω)‖ : ℂ)^2 at hm₂
  rw [hm₂, he, norm_mul, normalWeight_norm, one_mul, hm₁]
  simp [normalWeight]

theorem invariant_product_norm {f g m n p : H} {y z : E}
    (hf : f ∈ normalSpace a t y) (hg : g ∈ normalSpace a s z)
    (hm : ∀ᵐ ω ∂μ, m ω = (‖f ω‖ : ℂ)^2)
    (hn : ∀ᵐ ω ∂μ, n ω = (‖g ω‖ : ℂ)^2)
    (hp : ∀ᵐ ω ∂μ, p ω = f ω * g ω) :
    (RCLike.ofReal ‖p‖ : ℂ)^2 =
      ⟪(normalSpace a (Sum.elim t s) 0).starProjection m,
        (normalSpace a (Sum.elim t s) 0).starProjection n⟫ := by
  rw [← pairing_invariants a t s m n (modulus_mem_invariants a t hf hm)
      (modulus_mem_invariants a s hg hn),
    ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) p, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hm, hn, hp] with ω hm' hn' hp'
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (p ω), hp', norm_mul, RCLike.ofReal_mul, mul_pow, hm', hn']
  simp [RCLike.inner_apply, mul_comm]

#print axioms invariant_product_norm

end KiwiLean.R403.Transfer.Action
