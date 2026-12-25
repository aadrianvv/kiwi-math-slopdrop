import KiwiLean.R404.RingRoughSignalCoupling

/-! Any countable panel of critical signals is read on a common
probability space if each finite conjunction has a limiting price.
Neither a law on continuum paths nor an external representation
theorem is needed. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom.Signals
open Set MeasureTheory Filter
open KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped Classical Topology

theorem sample_prices {S : Set Signal} (prices : PositivePrices S)
    (ct : S.Countable) (ms : ∀ E ∈ S, ∀ k, MeasurableSet (E k)) :
    ∃ G : ℕ → ℝ → Config, (∀ k, MeasurePreserving (G k) uniform (siteLaw critical)) ∧
      ∀ E ∈ S, eventCauchy uniform (fun k => G k ⁻¹' E k) := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · let E : ℕ → Signal := fun _ _ => ∅
    exact ⟨_,recovered (E:=E) (fun _ _ => MeasurableSet.empty),by simp⟩
  obtain ⟨E,rfl⟩ := ct.exists_eq_range ne
  have mem : ∀ i, E i ∈ range E := fun _ => mem_range_self ..
  have meas := fun i => ms _ (mem i)
  refine ⟨_,recovered meas,?_⟩
  rintro _ ⟨i,rfl⟩
  exact read_prices prices mem meas i

#print axioms sample_prices
end KiwiLean.R404.GPSRoom.Signals
