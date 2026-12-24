import KiwiLean.S0004.OrderedSubset
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-! Lightweight physical data shared by the independent iid measure layer
and the AF geometric inequality. Neither XTT nor Prékopa is needed to define
and integrate the genuine complementary assignment mass. -/
namespace KiwiLean.S0004
open Set MeasureTheory
open scoped Pointwise BigOperators
noncomputable section

abbrev EndpointPlane := Fin 2 → ℝ

variable {m : ℕ}

/-- The actual, unnormalized-by-chord-width two-chain sum. -/
def assignmentMass (x : ℕ → ℝ) (U V : Fin m → ℝ) : ℝ :=
  ∑ S : Finset (Fin m), volume.real (selectedChain x U S) * volume.real (selectedChain x V Sᶜ)

lemma assignmentMass_nonneg (x : ℕ → ℝ) (U V : Fin m → ℝ) : 0≤assignmentMass x U V :=
  Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg

end
end KiwiLean.S0004
