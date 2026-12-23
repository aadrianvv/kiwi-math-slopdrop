module

public import KiwiLean.S0512.DualPointwise

@[expose] public section

namespace KiwiLean.S0512

open scoped BigOperators

noncomputable section

variable {Ω : Type*} [Fintype Ω]

lemma calibrated_dual_expectation_bound {mass : Ω → ℝ} {B : Ω → Bool} {X Y : Ω → ℝ}
    {d l : ℝ} (hmass : ∀ ω, 0 ≤ mass ω)
    (hmass1 : General.expectation mass (fun _ ↦ 1) = 1)
    (hX : General.PointCalibrated mass B X) (hY : General.PointCalibrated mass B Y)
    (hd : 1 / 2 < d) (hd1 : d < 1) (hl : 0 ≤ l) (hlE : l ≤ forecastE d)
    (hbound : 2 * (1 - dualC d l) * forecastE d / d ≤ dualA d l)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1) :
    General.disagreement mass X Y d ≤
      dualA d l * General.prior mass B + dualC d l * (1 - General.prior mass B) := by
  apply General.expectation_dual_bound_of_support hmass hmass1 hX hY
  intro ω hm
  apply dual_pointwise_of_domain (B ω) hd hd1 hl hlE hbound (hX0 ω) (hX1 ω) (hY0 ω) (hY1 ω)
  intro hB
  constructor
  · exact General.forecast_ne_zero_of_calibrated hmass hX hB hm
  · exact General.forecast_ne_zero_of_calibrated hmass hY hB hm

end

end KiwiLean.S0512
