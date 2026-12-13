import KiwiLean.P4a.MovingTransport
import KiwiLean.P4a.MovingPhysical
import KiwiLean.P4b.FBMExistence

/-! The two moving-boundary power savings for the original process on
nonnegative time. The barrier, not the realization, determines the
constants. In the first theorem even continuity of the barrier is not
needed; in the second, only positive-integer values are specified. -/
namespace KiwiLean.P4a
open Set ProbabilityTheory MeasureTheory Filter Real Asymptotics KiwiLean.P4b
open scoped NNReal
noncomputable section

universe u

theorem moving_survival (H : ℝ) (h₀ : 0 < H) (h₁ : H < 1)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (b : ℝ → ℝ)
    (hb : ∀ t : ℝ, 1 ≤ t → |b t| ≤ C * t^(H-ε)) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → ℝ), (∀ t, Measurable (X t)) → IsGaussianProcess X P →
        (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) → (∀ t, ∫ ω, X t ω ∂P = 0) →
        (∀ s t, cov[X s,X t;P] = ((s:ℝ)^(2*H) + (t:ℝ)^(2*H) - |(s:ℝ)-t|^(2*H))/2) →
        (fun T : ℝ ↦ P.real {ω | ∀ t : ℝ≥0, 1 ≤ (t:ℝ) → (t:ℝ) ≤ T → X t ω ≤ b t} /
          (K*T^(-(1-H))) - 1) =O[atTop] (fun T : ℝ ↦ T^(-δ)) := by
  obtain ⟨F⟩ := exists_fbm H ⟨h₀,h₁⟩
  obtain ⟨K,δ,hK,hδ,he⟩ := Moving.continuous_power_saving F h₀ h₁ hC hε b hb
  refine ⟨K,δ,hK,hδ,?_⟩
  intro Ω m P hP X hm hg hc hz hr
  simp_rw [Moving.continuous_realization F hm hg hc hz hr b]
  exact he

theorem integer_survival (H : ℝ) (h₀ : 0 < H) (h₁ : H < 1)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (b : ℕ → ℝ)
    (hb : ∀ n : ℕ, 0 < n → |b n| ≤ C * (n:ℝ)^(H-ε)) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → ℝ), (∀ t, Measurable (X t)) → IsGaussianProcess X P →
        (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) → (∀ t, ∫ ω, X t ω ∂P = 0) →
        (∀ s t, cov[X s,X t;P] = ((s:ℝ)^(2*H) + (t:ℝ)^(2*H) - |(s:ℝ)-t|^(2*H))/2) →
        (fun T : ℝ ↦ P.real {ω | ∀ n : ℕ, 0 < n → (n:ℝ) ≤ T → X n ω ≤ b n} /
          (K*T^(-(1-H))) - 1) =O[atTop] (fun T : ℝ ↦ T^(-δ)) := by
  obtain ⟨F⟩ := exists_fbm H ⟨h₀,h₁⟩
  obtain ⟨K,δ,hK,hδ,he⟩ := Moving.integer_power_saving F h₀ h₁ hC hε b hb
  refine ⟨K,δ,hK,hδ,?_⟩
  intro Ω m P hP X hm hg _ hz hr
  simp_rw [Moving.integer_realization F hm hg hz hr b]
  exact he

#print axioms moving_survival
#print axioms integer_survival
end
end KiwiLean.P4a
