module

public import KiwiLean.S0512.General

@[expose] public section

namespace KiwiLean.S0512

noncomputable section

variable {Ω : Type*} [Fintype Ω]

def reflectB (B : Ω → Bool) (ω : Ω) : Bool := !(B ω)

def reflectForecast (X : Ω → ℝ) (ω : Ω) : ℝ := 1 - X ω

omit [Fintype Ω] in
lemma outcome_reflectB (B : Ω → Bool) (ω : Ω) :
    General.outcome (reflectB B ω) = 1 - General.outcome (B ω) := by
  cases h : B ω <;> simp [reflectB, General.outcome, h]

lemma prior_reflectB (mass : Ω → ℝ) (B : Ω → Bool) :
    General.prior mass (reflectB B) =
      General.expectation mass (fun _ ↦ 1) - General.prior mass B := by
  unfold General.prior
  rw [show (fun ω ↦ General.outcome (reflectB B ω)) =
    (fun ω ↦ 1 - General.outcome (B ω)) by
      funext ω
      exact outcome_reflectB B ω]
  exact General.expectation_one_sub mass B

lemma prior_reflectB_eq_one_sub {mass : Ω → ℝ} {B : Ω → Bool}
    (hmass1 : General.expectation mass (fun _ ↦ 1) = 1) :
    General.prior mass (reflectB B) = 1 - General.prior mass B := by
  rw [prior_reflectB, hmass1]

lemma disagreement_reflectForecast (mass : Ω → ℝ) (X Y : Ω → ℝ) (d : ℝ) :
    General.disagreement mass (reflectForecast X) (reflectForecast Y) d =
      General.disagreement mass X Y d := by
  classical
  unfold General.disagreement General.expectation reflectForecast
  apply Finset.sum_congr rfl
  intro ω _
  have h : |(1 - X ω) - (1 - Y ω)| = |X ω - Y ω| := by
    rw [show (1 - X ω) - (1 - Y ω) = -(X ω - Y ω) by ring, abs_neg]
  change (if d ≤ |(1 - X ω) - (1 - Y ω)| then (1 : ℝ) else 0) * mass ω = _
  rw [h]

lemma fiberMass_reflectForecast (mass : Ω → ℝ) (X : Ω → ℝ) (x : ℝ) :
    General.fiberMass mass (reflectForecast X) x = General.fiberMass mass X (1 - x) := by
  classical
  unfold General.fiberMass
  rw [Finset.sum_filter, Finset.sum_filter]
  simp only [reflectForecast]
  apply Finset.sum_congr rfl
  intro ω _
  have h : (1 - X ω = x) ↔ (X ω = 1 - x) := by constructor <;> intro hω <;> linarith
  simp only [h]

lemma fiberOutcome_reflectB (mass : Ω → ℝ) (B : Ω → Bool) (X : Ω → ℝ) (x : ℝ) :
    General.fiberOutcome mass (reflectB B) (reflectForecast X) x =
      General.fiberMass mass X (1 - x) - General.fiberOutcome mass B X (1 - x) := by
  classical
  unfold General.fiberOutcome General.fiberMass
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  simp only [reflectForecast]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  rw [outcome_reflectB]
  by_cases h : X ω = 1 - x
  · simp [h]
    ring
  · have h' : ¬1 - X ω = x := by
      intro hω
      apply h
      linarith
    simp [h, h']

lemma pointCalibrated_reflectB {mass : Ω → ℝ} {B : Ω → Bool} {X : Ω → ℝ}
    (h : General.PointCalibrated mass B X) :
    General.PointCalibrated mass (reflectB B) (reflectForecast X) := by
  intro x
  rw [fiberOutcome_reflectB, fiberMass_reflectForecast, h (1 - x)]
  ring

omit [Fintype Ω] in
lemma reflectForecast_nonneg {X : Ω → ℝ} (hX : ∀ ω, X ω ≤ 1) (ω : Ω) :
    0 ≤ reflectForecast X ω := by
  unfold reflectForecast
  linarith [hX ω]

omit [Fintype Ω] in
lemma reflectForecast_le_one {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) (ω : Ω) :
    reflectForecast X ω ≤ 1 := by
  unfold reflectForecast
  linarith [hX ω]

end

end KiwiLean.S0512
