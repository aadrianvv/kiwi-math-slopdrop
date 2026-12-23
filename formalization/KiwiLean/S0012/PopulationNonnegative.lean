import KiwiLean.S0012.PopulationConvergence
import KiwiLean.S0012.PopulationMean

/-! The everywhere-defined population limit is nonnegative, including on
the exceptional trees where the telescoping increment series fails. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

theorem popLimit_nonnegative (m : ℝ) (hm : 0<m) (T : Tree) : 0≤popLimit m T := by
  by_cases h : Summable (fun n=>increment m n T)
  · exact ge_of_tendsto' (limit_of_summable h) (fun n=>population_nn hm n T)
  · simp [popLimit,tsum_eq_zero_of_not_summable h]

#print axioms popLimit_nonnegative
end
end KiwiLean.S0012
