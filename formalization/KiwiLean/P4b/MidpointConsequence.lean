import KiwiLean.P4b.SpeedComparison

/-! Consequences using the classical quarter exponent at the midpoint.
That numerical evaluation is kept explicit and separate. -/
namespace KiwiLean.P4b
open Set
noncomputable section

def QuarterGap (θ : ℝ → ℝ) : Prop :=
  ∃ c η₀ : ℝ, 0 < c ∧ 0 < η₀ ∧ η₀ ≤ 1/4 ∧
  ∀ η ∈ Ioo (0:ℝ) η₀,
    1/4+c*η ≤ θ (1/2-η) ∧ θ (1/2+η) ≤ 1/4-c*η ∧
    (1/2-η)*(1-(1/2-η)) < θ (1/2-η) ∧ θ (1/2+η) < (1/2+η)*(1-(1/2+η))

theorem quarter_gap {θ : ℝ → ℝ} (hθ : Principle θ) (hp : PositiveRates θ)
    (hq : θ (1/2) = 1/4) : QuarterGap θ := by
  obtain ⟨r,k,hr,hr',hk,he⟩ := near_linear hθ hp
  refine ⟨k,min r k,hk,lt_min hr hk,(min_le_left _ _).trans hr',?_⟩
  intro η hη
  have ha := hη.1
  have hb := hη.2.trans_le (min_le_left _ _)
  have hc := hη.2.trans_le (min_le_right _ _)
  have hlo := he (1/2-η) (1/2) (by linarith) (by linarith) (by linarith)
  have hhi := he (1/2) (1/2+η) (by linarith) (by linarith) (by linarith)
  rw [hq] at hlo hhi
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · linarith [sq_nonneg η, mul_pos hk ha]
  linarith [mul_lt_mul_of_pos_right hc ha]

#print axioms quarter_gap
end
end KiwiLean.P4b
