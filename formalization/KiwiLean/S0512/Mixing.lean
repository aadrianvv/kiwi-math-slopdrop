module

public import KiwiLean.S0512.General
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace KiwiLean.S0512

open scoped BigOperators

noncomputable section

variable {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]

def mixMass (μ : ℝ) (m₁ : Ω₁ → ℝ) (m₂ : Ω₂ → ℝ) : Ω₁ ⊕ Ω₂ → ℝ
  | Sum.inl ω => μ * m₁ ω
  | Sum.inr ω => (1 - μ) * m₂ ω

def mixB (B₁ : Ω₁ → Bool) (B₂ : Ω₂ → Bool) : Ω₁ ⊕ Ω₂ → Bool :=
  Sum.elim B₁ B₂

def mixForecast (X₁ : Ω₁ → ℝ) (X₂ : Ω₂ → ℝ) : Ω₁ ⊕ Ω₂ → ℝ :=
  Sum.elim X₁ X₂

omit [Fintype Ω₁] [Fintype Ω₂] in
lemma mixMass_nonneg {μ : ℝ} {m₁ : Ω₁ → ℝ} {m₂ : Ω₂ → ℝ}
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hm₁ : ∀ ω, 0 ≤ m₁ ω)
    (hm₂ : ∀ ω, 0 ≤ m₂ ω) (ω : Ω₁ ⊕ Ω₂) : 0 ≤ mixMass μ m₁ m₂ ω := by
  cases ω <;> simp only [mixMass]
  · exact mul_nonneg hμ₀ (hm₁ _)
  · exact mul_nonneg (sub_nonneg.mpr hμ₁) (hm₂ _)

lemma expectation_mixMass (μ : ℝ) (m₁ : Ω₁ → ℝ) (m₂ : Ω₂ → ℝ)
    (f₁ : Ω₁ → ℝ) (f₂ : Ω₂ → ℝ) :
    General.expectation (mixMass μ m₁ m₂) (Sum.elim f₁ f₂) =
      μ * General.expectation m₁ f₁ + (1 - μ) * General.expectation m₂ f₂ := by
  classical
  unfold General.expectation
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mixMass]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro ω _
    ring
  · apply Finset.sum_congr rfl
    intro ω _
    ring

lemma mixMass_total (μ : ℝ) (m₁ : Ω₁ → ℝ) (m₂ : Ω₂ → ℝ) :
    General.expectation (mixMass μ m₁ m₂) (fun _ ↦ 1) =
      μ * General.expectation m₁ (fun _ ↦ 1) +
        (1 - μ) * General.expectation m₂ (fun _ ↦ 1) := by
  simpa using expectation_mixMass μ m₁ m₂ (fun _ ↦ 1) (fun _ ↦ 1)

lemma mixMass_total_eq_one {μ : ℝ} {m₁ : Ω₁ → ℝ} {m₂ : Ω₂ → ℝ}
    (hm₁ : General.expectation m₁ (fun _ ↦ 1) = 1)
    (hm₂ : General.expectation m₂ (fun _ ↦ 1) = 1) :
    General.expectation (mixMass μ m₁ m₂) (fun _ ↦ 1) = 1 := by
  rw [mixMass_total, hm₁, hm₂]
  ring

lemma prior_mixMass (μ : ℝ) (m₁ : Ω₁ → ℝ) (m₂ : Ω₂ → ℝ)
    (B₁ : Ω₁ → Bool) (B₂ : Ω₂ → Bool) :
    General.prior (mixMass μ m₁ m₂) (mixB B₁ B₂) =
      μ * General.prior m₁ B₁ + (1 - μ) * General.prior m₂ B₂ := by
  unfold General.prior mixB
  rw [show (fun ω ↦ General.outcome (Sum.elim B₁ B₂ ω)) =
    Sum.elim (fun ω ↦ General.outcome (B₁ ω)) (fun ω ↦ General.outcome (B₂ ω)) by
      funext ω
      cases ω <;> rfl]
  exact expectation_mixMass μ m₁ m₂ (fun ω ↦ General.outcome (B₁ ω))
    (fun ω ↦ General.outcome (B₂ ω))

lemma disagreement_mixMass (μ : ℝ) (m₁ : Ω₁ → ℝ) (m₂ : Ω₂ → ℝ)
    (X₁ Y₁ : Ω₁ → ℝ) (X₂ Y₂ : Ω₂ → ℝ) (d : ℝ) :
    General.disagreement (mixMass μ m₁ m₂) (mixForecast X₁ X₂) (mixForecast Y₁ Y₂) d =
      μ * General.disagreement m₁ X₁ Y₁ d +
        (1 - μ) * General.disagreement m₂ X₂ Y₂ d := by
  classical
  unfold General.disagreement General.expectation mixForecast
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mixMass]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro ω _
    by_cases h : d ≤ |X₁ ω - Y₁ ω| <;> simp [h, mul_comm]
  · apply Finset.sum_congr rfl
    intro ω _
    by_cases h : d ≤ |X₂ ω - Y₂ ω| <;> simp [h, mul_comm]

lemma fiberMass_mixMass (μ : ℝ) (m₁ : Ω₁ → ℝ) (m₂ : Ω₂ → ℝ)
    (X₁ : Ω₁ → ℝ) (X₂ : Ω₂ → ℝ) (x : ℝ) :
    General.fiberMass (mixMass μ m₁ m₂) (mixForecast X₁ X₂) x =
      μ * General.fiberMass m₁ X₁ x + (1 - μ) * General.fiberMass m₂ X₂ x := by
  classical
  simp only [General.fiberMass, Finset.sum_filter]
  rw [Fintype.sum_sum_type]
  simp only [mixForecast, mixMass, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro ω _
    by_cases h : X₁ ω = x <;> simp [h]
  · apply Finset.sum_congr rfl
    intro ω _
    by_cases h : X₂ ω = x <;> simp [h]

lemma fiberOutcome_mixMass (μ : ℝ) (m₁ : Ω₁ → ℝ) (m₂ : Ω₂ → ℝ)
    (B₁ : Ω₁ → Bool) (B₂ : Ω₂ → Bool) (X₁ : Ω₁ → ℝ) (X₂ : Ω₂ → ℝ) (x : ℝ) :
    General.fiberOutcome (mixMass μ m₁ m₂) (mixB B₁ B₂) (mixForecast X₁ X₂) x =
      μ * General.fiberOutcome m₁ B₁ X₁ x +
        (1 - μ) * General.fiberOutcome m₂ B₂ X₂ x := by
  classical
  simp only [General.fiberOutcome, Finset.sum_filter]
  rw [Fintype.sum_sum_type]
  simp only [mixForecast, mixB, mixMass, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro ω _
    by_cases h : X₁ ω = x
    · simp [h]
      ring
    · simp [h]
  · apply Finset.sum_congr rfl
    intro ω _
    by_cases h : X₂ ω = x
    · simp [h]
      ring
    · simp [h]

lemma pointCalibrated_mixMass {μ : ℝ} {m₁ : Ω₁ → ℝ} {m₂ : Ω₂ → ℝ}
    {B₁ : Ω₁ → Bool} {B₂ : Ω₂ → Bool} {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ}
    (h₁ : General.PointCalibrated m₁ B₁ X₁)
    (h₂ : General.PointCalibrated m₂ B₂ X₂) :
    General.PointCalibrated (mixMass μ m₁ m₂) (mixB B₁ B₂) (mixForecast X₁ X₂) := by
  intro x
  rw [fiberOutcome_mixMass, fiberMass_mixMass, h₁ x, h₂ x]
  ring

end

end KiwiLean.S0512
