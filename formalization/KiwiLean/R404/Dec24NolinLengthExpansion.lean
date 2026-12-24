import KiwiLean.R404.Dec24CommonStripWindow
/-! Nolin (2008) Remark 36, not just Corollary 35: by choosing the
square-crossing threshold sufficiently small the corresponding characteristic
length can be larger than any fixed multiple of the original length. Allows
use of Theorem 26 on any *fixed* multiple of the sequence's physical scale.
No proportionality between the inverse length and a limiting time is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock
open scoped Topology
def PublishedLengthAmplification : Prop :=
  ∀ ε:ℝ,0<ε→ε<1/2→∀ M:ℝ,0<M→∃ ε':ℝ,0<ε' ∧ ε'<1/2 ∧ ∃ η:ℝ,0<η ∧
    ∀ p:Bias, (p:ℝ)≠1/2→|(p:ℝ)-1/2|<η→M*(nolinLength ε p:ℝ)≤(nolinLength ε' p:ℝ)

theorem physical_window_at_any_fixed_scale {ε q g η Λ c A:ℝ} (P:PublishedStrips ε q g η)
    (amp:PublishedLengthAmplification)(a0:0<A)(lp:0<Λ)(sharp:PowerOrder (fun R=>Clock.weight (diskExit R)) c) :
    ∃ ε':ℝ,0<ε' ∧ ε'<1/2 ∧ ∀ p:ℝ→Bias,SmallBias Λ p →
       ∀ᶠ R:ℝ in atTop,embeddedWindow (p R) (nolinLength ε') (A*R) := by
  obtain ⟨d,hd,base⟩:=published_window P lp sharp
  obtain ⟨e,ep,eh,ρ,rp,larger⟩:=amp ε P.epsilon_pos P.epsilon_half (A/d) (div_pos a0 hd)
  refine ⟨e,ep,eh,fun p hp=>?_⟩
  filter_upwards [base p hp,smallBias_near hp rp] with R scale small
  rcases scale with eq|scale
  · exact Or.inl eq
  · by_cases eq:(p R:ℝ)=1/2
    · exact Or.inl eq
    · right
      have h:=mul_le_mul_of_nonneg_left scale (div_nonneg a0.le hd.le)
      rw [←mul_assoc,div_mul_cancel₀ _ hd.ne'] at h
      exact h.trans (larger (p R) eq small)
#print axioms physical_window_at_any_fixed_scale
end KiwiLean.R404.Triangular.OrdinaryArms
