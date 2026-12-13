import KiwiLean.P4b.QuarterRealization
import KiwiLean.P4b.FBMBarrier
import KiwiLean.P4b.QuarterFactor
import KiwiLean.P4b.QuarterTails

/-! The integrated Brownian exponent is exactly one quarter. This
direct proof uses the slope-variable idea of Dembo, Ding and Gao
(arXiv:1205.5596) with distinct integer and continuous contact tests.
No integrated-walk asymptotic or first-passage formula is assumed. -/
namespace KiwiLean.P4b
open Real

universe u v

theorem StationaryRates.quarter {θ : ℝ → ℝ} (hθ : StationaryRates.{u} θ)
    (F : FBM.{v} (1/2)) : θ (1/2) = 1/4 := by
  obtain ⟨α,ha,he⟩ := F.area_barrier
  refine hθ.quarter_of_blocks F ha (F.prepends ?_) F.factorizes F.small_tails
  intro r hr
  simpa only [neg_mul] using he r hr

#print axioms StationaryRates.quarter
end KiwiLean.P4b
