import KiwiLean.S0012.PopulationAbsolute
import KiwiLean.S0012.PopulationMean
import KiwiLean.S0012.PopulationConvergence
import KiwiLean.S0012.PositiveSmoothing
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A summable annealed L¹ innovation bound certifies the literal GW
population limit, normalized with mean one and positive on every
descendant almost surely. No martingale convergence theorem is assumed. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

/-- A summable L¹ increment bound preserves the mean, rather than merely
yielding a nonnegative a.s. limit with possible loss of mass. -/
theorem popLimit_mean_of_increments (ν : Measure ℕ) [IsProbabilityMeasure ν] (m : ℝ)
    (hI : ∀ n, Integrable (increment m n) (gw ν))
    (hs : Summable (fun n => ∫ T, ‖increment m n T‖ ∂gw ν))
    (hzero : ∀ n, ∫ T, increment m n T ∂gw ν = 0)
    (hint : Integrable (fun T => ∑' n, increment m n T) (gw ν)) :
    ∫ T, popLimit m T ∂gw ν = 1 := by
  change (∫ T, (1:ℝ)+(∑' n,increment m n T) ∂gw ν)=1
  rw [integral_add (integrable_const 1) hint,← integral_tsum_of_summable_integral_norm hI hs]
  simp [hzero]

variable (ν : Measure ℕ) [IsProbabilityMeasure ν] {m : ℝ} (hm : 0<m) (hν : offspringMean ν=ENNReal.ofReal m)

include hm hν in
theorem population_limit_of_summable_L1 (hs : Summable (fun n => ∫ T, ‖increment m n T‖ ∂gw ν)) :
    (∀ᵐ T ∂gw ν, Tendsto (fun n => population m n T) atTop (𝓝 (popLimit m T))) ∧
    Integrable (popLimit m) (gw ν) ∧ (∫ T, popLimit m T ∂gw ν)=1 := by
  have hi := increment_integrable ν hm hν
  obtain ⟨hA,hS⟩:=absolute_population_budget (gw ν) (increment m) (measurable_increment m) hi hs
  have hc : ∀ᵐ T ∂gw ν,Tendsto (fun n=>population m n T) atTop (𝓝 (popLimit m T)) :=
    hA.mono fun _ h=>limit_of_summable h
  exact ⟨hc,(integrable_const 1).add hS,popLimit_mean_of_increments ν m hi hs (increment_mean_zero ν hm hν) hS⟩

#print axioms population_limit_of_summable_L1
end
end KiwiLean.S0012
