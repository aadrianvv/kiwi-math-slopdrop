import KiwiLean.R033.InitialAverage

/-! A common component of the accepted initial samples, outside a small
exceptional set of suffixes. The weight is uniform in the number of blocks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

def InitialOverlap (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F)) (d : ℕ → ℕ)
    (L η : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c ∈ Ioo (0:ℝ) 1, ∀ k : ℕ, 0 < k →
    ∃ (E : Set (DyadicWorld F)) (b : ℝ), MeasurableSet E ∧ 0 < b ∧ c*b ≤ W.real E ∧
    ∀ᶠ n in atTop, ∃ U : Set (DyadicWorld F), MeasurableSet U ∧
      (initialCond F W d L η n).real Uᶜ ≤ δ ∧
      ∀ z ∈ U, let B := initialSection k (symmetricPhysicalEvent F (terminalCut (d n)) L η) z
               E ⊆ B ∧ W.real B ≤ b

end KiwiLean.R033
