import KiwiLean.S0012.PopulationMeanL1
import KiwiLean.S0012.PopulationNonnegative

/-! Normalized finite-generation populations have a strictly positive
limit on every descendant, simultaneously. The measurably re-rooted
argument is isolated from expansion of the population's telescoping sum. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

theorem ae_property_all_descendants (ν : Measure ℕ) [IsProbabilityMeasure ν] {P : Tree→Prop}
    (h : ∀ᵐ T ∂gw ν,P T) : ∀ᵐ T ∂gw ν,∀ v : Address,P (below T v) :=
  ae_all_iff.mpr (fun v=>(below_preserving ν v).quasiMeasurePreserving.tendsto_ae h)

theorem normalized_limit_positive (ν : Measure ℕ) [IsProbabilityMeasure ν] {m : ℝ} (hm : 0<m)
    (hν : offspringMean ν=ENNReal.ofReal m) (hs : Summable (fun n => ∫ T, ‖increment m n T‖ ∂gw ν))
    (hL : ∀ᵐ k ∂ν, 1 ≤ k) (hbr : ν (Set.Ici 2) ≠ 0) :
    ∀ᵐ T ∂gw ν, ∀ v : Address, 0<popLimit m (below T v) := by
  have HC := population_limit_of_summable_L1 ν hm hν hs
  have hn := ae_of_all (gw ν) (popLimit_nonnegative m hm)
  exact ae_property_all_descendants ν (P:=fun T=>0<popLimit m T) (ae_strict_pos_of_smoothing ν hm hL hbr
    (measurable_popLimit m) HC.2.2 hn (popLimit_smoothing ν m HC.1))

#print axioms normalized_limit_positive
end
end KiwiLean.S0012
