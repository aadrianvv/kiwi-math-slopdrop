import KiwiLean.P4a.PerronRate
import KiwiLean.P4a.PerronExtended

/-! Full-space block decay at the identified physical exponent. -/
namespace KiwiLean.P4a.Perron
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S}
    {T : ℝ → Op μ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {e : V μ →ₗᵢ[ℝ] F} {p : F →L[ℝ] V μ}

theorem Flow.priced_block (h : Flow T) {H : ℝ} (hv : Priced T H) (he : ∀ v w, ⟪e v,w⟫ = ⟪v,p w⟫) (hp : ‖p‖ ≤ 1) :
    ∃ (C b : ℝ) (f g : V μ), 0 < C ∧ 0 < b ∧ b < 1 ∧
      (∀ᵐ w ∂μ, 0 < f w) ∧ (∀ᵐ w ∂μ, 0 < g w) ∧ ⟪g,f⟫ = 1 ∧
      (∀ n : ℕ, ‖(exp (1-H) • pad e p (T 1))^n - (innerSL ℝ (e g)).smulRight (e f)‖ ≤ C * b^n) ∧
      (∀ n : ℕ, ‖(exp (1-H) • pad e p (T 1))^n‖ ≤ C) ∧
      (∀ s : ℝ, 0 < s → ∀ x, ⟪g,T s x⟫ = exp (-(1-H)*s) * ⟪g,x⟫) ∧
      ∀ s : ℝ, 0 < s → ∀ x, ⟪e g,pad e p (T s) x⟫ = exp (-(1-H)*s) * ⟪e g,x⟫ := by
  obtain ⟨θ,C,b,f,g,_,hC,hb,hb',hf,hg,hgf,hr,hbounded,hl,hl'⟩ :=
    h.extend_block he hp
  have hθ := hv.rate hg hl
  subst θ
  exact ⟨C,b,f,g,hC,hb,hb',hf,hg,hgf,hr,hbounded,hl,hl'⟩

#print axioms Flow.priced_block
end
end KiwiLean.P4a.Perron
