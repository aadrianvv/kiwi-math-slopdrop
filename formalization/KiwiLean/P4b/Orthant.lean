import Mathlib.MeasureTheory.Measure.Real

/-! Probability of a finite lower orthant, including its boundary. -/
namespace KiwiLean.P4b.Gauss
open MeasureTheory
noncomputable section

def Orthant {Ω ι : Type*} [MeasurableSpace Ω] (X : Ω → (ι → ℝ)) (μ : Measure Ω)
    (x : ι → ℝ) : ℝ := μ.real {ω | X ω ≤ x}

end
end KiwiLean.P4b.Gauss
