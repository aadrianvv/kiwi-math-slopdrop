import KiwiLean.R007.ExactRankedOnePart
import KiwiLean.R007.ExactModalPooledNumerator
/-! For the original one-partition ranking, all exact integer-area
and graphical conditioning is discharged. The sole remaining input
is a positive *ordinary*, before-size, modal-side coefficient. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT
open scoped ENNReal NNReal Topology
theorem first_two_from_ordinary_modal {θ c:ℝ} (cp:0<c)(ordinary:OrdinaryModalSharp θ c):
    Tendsto (fun n:ℕ => (n:ℝ)^(θ/2)*(conjugateProbability n).toReal) atTop
        (𝓝 (continuumArea b^(θ/2)*c)) ∧
    Tendsto (fun n:ℕ => ((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal) atTop
        (𝓝 (continuumArea b^(θ/2)*c)) :=
  PartitionSmooth.genuine_pooled_to_first_two θ c (genuine_pooled_numerator cp ordinary)
theorem first_two_positive {θ c:ℝ} (cp:0<c)(ordinary:OrdinaryModalSharp θ c):
    ∃ C:ℝ, 0<C ∧
       Tendsto (fun n:ℕ => (n:ℝ)^(θ/2)*(conjugateProbability n).toReal) atTop (𝓝 C) ∧
       Tendsto (fun n:ℕ => ((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal) atTop (𝓝 C) :=
  ⟨_, mul_pos (Real.rpow_pos_of_pos continuum_area_at_center_pos _) cp, first_two_from_ordinary_modal cp ordinary⟩
#print axioms first_two_from_ordinary_modal
#print axioms first_two_positive
end KiwiLean.R007.BlockFourier.Temperature

