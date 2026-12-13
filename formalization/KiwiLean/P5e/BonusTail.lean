import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A clipped expectation lower bound gives a constant probability of
a long chain, even after imposing a high-probability path constraint. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory Set
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Ω → ℝ} {H : ℝ}

theorem integrable_clip (hH : 0 ≤ H) (hG : Measurable G) (h0 : ∀ᵐ ω ∂μ, 0 ≤ G ω) :
    Integrable (fun ω ↦ min (G ω) H) μ := by
  refine (integrable_const H).mono' (hG.min measurable_const).aestronglyMeasurable ?_
  filter_upwards [h0] with ω hω
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min hω hH)]
  exact min_le_right _ _

theorem quarter_tail (hH : 0 < H) (hG : Measurable G) (h0 : ∀ᵐ ω ∂μ, 0 ≤ G ω)
    (hp : 1/4 ≤ (∫ ω, min (G ω) H ∂μ) / H) : 1/8 ≤ μ.real {ω | H/8 ≤ G ω} := by
  let S := {ω | H/8 ≤ G ω}
  have hs : MeasurableSet S := measurableSet_le measurable_const hG
  have hh (ω : Ω) : min (G ω) H ≤ H/8 + S.indicator (fun _ ↦ H) ω := by
    by_cases h : ω ∈ S
    · rw [indicator_of_mem h]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (by positivity))
    rw [indicator_of_notMem h,add_zero]
    exact (min_le_left _ _).trans (le_of_not_ge h)
  have he := integral_mono (integrable_clip hH.le hG h0)
    ((integrable_const (H/8)).add ((integrable_const H).indicator hs)) hh
  simp only [Pi.add_apply] at he
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hs),
    integral_const,integral_indicator_const H hs,probReal_univ,one_smul,smul_eq_mul] at he
  apply le_of_mul_le_mul_right _ hH
  linarith only [he,(le_div_iff₀ hH).mp hp]

theorem quarter_cap (hH : 0 < H) (hG : Measurable G) (h0 : ∀ᵐ ω ∂μ, 0 ≤ G ω)
    (hp : 1/4 ≤ (∫ ω, min (G ω) H ∂μ) / H) {C : Set Ω} (hcap : μ.real Cᶜ ≤ 1/16) :
    1/16 ≤ μ.real ({ω | H/8 ≤ G ω} ∩ C) := by
  let S := {ω | H/8 ≤ G ω}
  have hs : S ⊆ S ∩ C ∪ Cᶜ := by
    intro ω hω
    by_cases h : ω ∈ C
    · exact .inl ⟨hω,h⟩
    exact .inr h
  have hh := (quarter_tail hH hG h0 hp).trans
    ((measureReal_mono hs).trans (measureReal_union_le _ _))
  linarith only [hh,hcap]

#print axioms quarter_tail
#print axioms quarter_cap
end
end KiwiLean.P5e.Bonus