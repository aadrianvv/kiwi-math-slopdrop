import KiwiLean.R404.Dec24OrdinaryRoundArms
/-! Macroscopic round six-arm event, in the fixed real-window quantifier order. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Function
open scoped ENNReal Topology
def PublishedRound (p:ℝ→Set.Icc (0:ℝ) 1) (D C β:ℝ) : Prop :=
  ∀ u v:ℝ,0<u→u<v→2*v≤D→∀ᶠ R:ℝ in atTop, ∀ c:Site,
    (siteLaw (p R)).real (mixedRound R (scaledEquilateral R c) u v) ≤ C*(u/v)^(2+β)

end KiwiLean.R404.Triangular.OrdinaryArms
