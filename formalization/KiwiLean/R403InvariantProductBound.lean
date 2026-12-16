import KiwiLean.R403InvariantProduct

/-! A pointwise upper bound on the common conditional squared modulus gives
an operator-norm bound for multiplication across the two normal lines. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section

namespace KiwiLean.R403.Transfer.Action

variable {E X I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    (a : Action E μ) (t : I → E) (s : J → E)

local notation "H" => Lp ℂ 2 μ

theorem invariant_product_norm_sq_le {f g m n p : H} {y z : E} {C : ℝ}
    (hf : f ∈ normalSpace a t y) (hg : g ∈ normalSpace a s z)
    (hm : ∀ᵐ ω ∂μ, m ω = (‖f ω‖ : ℂ)^2)
    (hn : ∀ᵐ ω ∂μ, n ω = (‖g ω‖ : ℂ)^2)
    (hp : ∀ᵐ ω ∂μ, p ω = f ω * g ω)
    (hC : ∀ᵐ ω ∂μ,
      (((normalSpace a (Sum.elim t s) 0).starProjection n : H) ω).re ≤ C) :
    ‖p‖^2 ≤ C * ‖f‖^2 := by
  let B := normalSpace a (Sum.elim t s) 0
  let v : H := B.starProjection n
  have he := invariant_product_norm a t s hf hg hm hn hp
  change (RCLike.ofReal ‖p‖ : ℂ)^2 = ⟪B.starProjection m, v⟫ at he
  have orth := B.starProjection_inner_eq_zero m v (Submodule.starProjection_apply_mem _ _)
  rw [inner_sub_left, sub_eq_zero] at orth
  rw [← orth, L2.inner_def] at he
  have f2 : (RCLike.ofReal ‖f‖ : ℂ)^2 =
      ∫ ω, (⟪f ω, f ω⟫ : ℂ) ∂μ := by rw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f, L2.inner_def]
  have hi := L2.integrable_inner (𝕜 := ℂ) m v
  have hf' := L2.integrable_inner (𝕜 := ℂ) f f
  have he := congrArg (RCLike.re : ℂ → ℝ) he
  have f2 := congrArg (RCLike.re : ℂ → ℝ) f2
  rw [← integral_re hi] at he
  rw [← integral_re hf'] at f2
  simp only [RCLike.ofReal_re, ← RCLike.ofReal_pow] at he f2
  change ‖p‖^2 = ∫ ω, (⟪m ω, v ω⟫ : ℂ).re ∂μ at he
  change ‖f‖^2 = ∫ ω, (⟪f ω, f ω⟫ : ℂ).re ∂μ at f2
  rw [he, f2, ← integral_const_mul]
  apply integral_mono_ae hi.re (hf'.re.const_mul C)
  filter_upwards [hm, hC] with ω ham hb
  change (v ω).re ≤ C at hb
  rw [ham, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f ω)]
  simp [RCLike.inner_apply, pow_two]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

#print axioms invariant_product_norm_sq_le

end KiwiLean.R403.Transfer.Action
