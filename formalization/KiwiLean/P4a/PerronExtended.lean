import KiwiLean.P4a.PerronBlock
import KiwiLean.P4a.PerronPad

/-! Block-product input on the full space. The left functional also
pairs correctly with the surviving final fractional interval. -/
namespace KiwiLean.P4a.Perron
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S}
    {T : ℝ → Op μ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {e : V μ →ₗᵢ[ℝ] F} {p : F →L[ℝ] V μ}

theorem Flow.extend_block (h : Flow T) (he : ∀ v w, ⟪e v,w⟫ = ⟪v,p w⟫) (hp : ‖p‖ ≤ 1) :
    ∃ (θ C b : ℝ) (f g : V μ), 0 ≤ θ ∧ 0 < C ∧ 0 < b ∧ b < 1 ∧
      (∀ᵐ w ∂μ, 0 < f w) ∧ (∀ᵐ w ∂μ, 0 < g w) ∧ ⟪g,f⟫ = 1 ∧
      (∀ n : ℕ, ‖(exp θ • pad e p (T 1))^n - (innerSL ℝ (e g)).smulRight (e f)‖ ≤ C * b^n) ∧
      (∀ n : ℕ, ‖(exp θ • pad e p (T 1))^n‖ ≤ C) ∧
      (∀ s : ℝ, 0 < s → ∀ x, ⟪g,T s x⟫ = exp (-θ*s) * ⟪g,x⟫) ∧
      ∀ s : ℝ, 0 < s → ∀ x, ⟪e g,pad e p (T s) x⟫ = exp (-θ*s) * ⟪e g,x⟫ := by
  obtain ⟨θ,K,b,f,g,hθ,hK,hb,hb',hf,hg,hgf,hr,hl⟩ := h.block
  let A := exp θ • pad e p (T 1)
  let R := (innerSL ℝ (e g)).smulRight (e f)
  let D := max K ‖(1 : F →L[ℝ] F) - R‖
  let C := D + ‖R‖
  have hd : 0 < D := hK.trans_le (le_max_left _ _)
  have hc : D ≤ C := le_add_of_nonneg_right (norm_nonneg _)
  have hpow (n : ℕ) : ‖A^n - R‖ ≤ D * b^n := by
    rcases Nat.eq_zero_or_pos n with hz|hn
    · rw [hz,pow_zero,pow_zero,mul_one]
      exact le_max_right _ _
    unfold A
    rw [pad_smul]
    exact (pad_rank_bound he hp _ f g hn).trans ((hr n).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  refine ⟨θ,C,b,f,g,hθ,hd.trans_le hc,hb,hb',hf,hg,hgf,
    fun n ↦ (hpow n).trans (mul_le_mul_of_nonneg_right hc (by positivity)),?_,hl,?_⟩
  · intro n
    have hu := (hpow n).trans (mul_le_of_le_one_right hd.le
      (pow_le_one₀ hb.le hb'.le (n := n)))
    exact (norm_le_norm_sub_add (A^n) R).trans (add_le_add_left hu _)
  intro s hs x
  rw [pad_apply,e.inner_map_map,hl _ hs,he]

#print axioms Flow.extend_block
end
end KiwiLean.P4a.Perron
