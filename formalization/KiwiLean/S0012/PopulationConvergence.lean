import KiwiLean.S0012.PopulationTelescoping
import KiwiLean.S0012.PopulationGenericSmoothing

/-! Literal convergence and true descendant smoothing from summable
absolute innovations on the normalized finite-generation population. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

theorem popLimit_smoothing (ν : Measure ℕ) [IsProbabilityMeasure ν] (m : ℝ)
    (hc : ∀ᵐ T ∂gw ν, Tendsto (fun n => population m n T) atTop (𝓝 (popLimit m T))) :
    ∀ᵐ T ∂gw ν, popLimit m T = (∑ i ∈ Finset.range (T []), popLimit m (below T [i])) / m :=
  ae_smoothing_of_limits ν m (population m) (popLimit m) (population_succ m) hc
#print axioms popLimit_smoothing

end
end KiwiLean.S0012
