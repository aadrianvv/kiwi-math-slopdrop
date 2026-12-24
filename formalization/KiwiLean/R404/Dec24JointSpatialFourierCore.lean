import KiwiLean.R404.Dec24GoodSpatialCutoffCore
import KiwiLean.R404.Dec24FiniteRadiusPowerCore
import KiwiLean.R404.Dec24ShellInputCore

/-! The exact joint input specification for compact cardinality profiles. -/

noncomputable section
open Set Filter MeasureTheory Function
open scoped ENNReal NNReal Classical Real BigOperators Topology
namespace KiwiLean.R404.Triangular
def JointSpatialFourierInputs : Prop :=
  ∀ (lam : ℝ) (P : Bool → NearCriticalSpatialPath lam), ∃ (A B c : ℝ),
    0 ≤ A ∧ 0 ≤ B ∧ 0 < c ∧
    (∀ s, ∀ᶠ R : ℝ in atTop, FiniteRadiusPowerInputs ((P s).p R) A B c) ∧
    (∀ L : ℝ, ∃ K ≥ L, GoodSpatialCutoff P K) ∧
    ∀ s, HasWindowShellEstimates (P s)


end KiwiLean.R404.Triangular
end
