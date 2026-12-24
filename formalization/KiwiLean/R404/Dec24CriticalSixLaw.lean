import KiwiLean.R404.Dec24OrdinaryRoundArms
import KiwiLean.R398.ArmDomain
/-! The fixed-annulus critical six-arm estimate has no near-critical dependencies. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory
open scoped Topology
def CriticalSix (C β:ℝ):Prop := ∀ u v:ℝ,0<u→u<v→∀ᶠ R:ℝ in atTop,∀ c:Site,
    (siteLaw KiwiLean.R398.Arm.critical).real (mixedRound R (scaledEquilateral R c) u v) ≤ C*(u/v)^(2+β)
end KiwiLean.R404.Triangular.OrdinaryArms
