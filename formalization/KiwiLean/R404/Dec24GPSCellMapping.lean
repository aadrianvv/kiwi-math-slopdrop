import Mathlib.MeasureTheory.Measure.Portmanteau
import KiwiLean.R404.ShortcutWeakVaryingClock

/-! Extract an ordinary GPS scalar measurement from a state-marked
finite-measure law in any metric realization of the published weak
topology. This uses a continuity cell for the limiting area almost
surely, not continuity of the random area as a function of the state.
Combined with Dec24FiniteMeasuredGraphs, different annuli may each have
their own realization and need not be coupled in the continuum. -/
noncomputable section
namespace KiwiLean.R404.UnmarkedArea
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

private theorem finite_measure_fixed_cell {E I : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [Nonempty E] {l : Filter I} {m : I → FiniteMeasure E} {v : FiniteMeasure E}
    (conv : Tendsto m l (𝓝 v)) (cell : Set E) (edge : (v : Measure E) (frontier cell) = 0) :
    Tendsto (fun n => m n cell) l (𝓝 (v cell)) := by
  by_cases z : v = 0
  · subst v
    simp only [FiniteMeasure.coeFn_zero, Pi.zero_apply]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => (m n).mass) l (𝓝 0) by simpa only [FiniteMeasure.zero_mass] using conv.mass)
      (fun _ => zero_le) (fun n => (m n).apply_le_mass _)
  have hn := FiniteMeasure.tendsto_normalize_of_tendsto conv z
  have clear : v.normalize (frontier cell) = 0 := by
    rw [v.normalize_eq_of_nonzero z, (v.null_iff_toMeasure_null _).mpr edge, mul_zero]
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hn clear
  simpa only [←FiniteMeasure.self_eq_mass_mul_normalize] using conv.mass.mul h

theorem critical_state_and_fixed_cell
    {A X E : Type*} [PseudoMetricSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Nonempty E]
    {μn : ℕ → ProbabilityMeasure A} {μ : ProbabilityMeasure A}
    (hWeak : Tendsto μn atTop (𝓝 μ))
    (state : A → X) (cs : Continuous state)
    (area : A → FiniteMeasure E) (ca : Continuous area) (ma : Measurable area)
    (cell : Set E) (ms : MeasurableSet cell)
    (edge : (μ : Measure A) {z | (area z : Measure E) (frontier cell) ≠ 0} = 0) :
    Tendsto (fun n => (μn n).map (fun w => (state w,(area w : Measure E).real cell))) atTop
      (𝓝 (μ.map (fun w => (state w,(area w : Measure E).real cell)))) := by
  let f := fun w => (state w,(area w : Measure E).real cell)
  have mval : Measurable (fun w => (area w : Measure E).real cell) :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe ms).comp (measurable_subtype_coe.comp ma))
  have m : Measurable f := cs.measurable.prodMk mval
  apply tendsto_probabilityMeasure_of_varying_map hWeak (fun _ => f) f
    (fun n => ⟨m,rfl⟩) ⟨m,rfl⟩ _ edge
  intro k x y _ xy good
  have ay := (ca.tendsto y).comp xy
  have yz : (area y : Measure E) (frontier cell) = 0 := by simpa using good
  have eval := finite_measure_fixed_cell ay cell yz
  have realval : Tendsto (fun j => (area (x j) : Measure E).real cell) atTop
      (𝓝 ((area y : Measure E).real cell)) :=
    (NNReal.continuous_coe.continuousAt.tendsto.comp eval)
  exact ((cs.tendsto y).comp xy).prodMk_nhds realval

#print axioms critical_state_and_fixed_cell
end KiwiLean.R404.UnmarkedArea
end
