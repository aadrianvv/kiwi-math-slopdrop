import KiwiLean.R404.RingRoughSignalLimit

/-! Coordinate convergence in probability for the common sample.
The indicator may be replaced at every mesh on a null set. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom.Signals
open Set MeasureTheory Filter
open scoped Classical Topology

theorem steady_event {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : ℕ → Set Ω} (ms : ∀ n, MeasurableSet (A n))
    (lim : ∀ᵐ x ∂μ, ∀ᶠ p : ℕ × ℕ in atTop, (x ∈ A p.1 ↔ x ∈ A p.2)) :
    eventCauchy μ A := by
  let E := fun p : ℕ × ℕ => errors (A p.1) (A p.2)
  have read (p) : MeasurableSet (E p) :=
    ((ms _).diff (ms _)).union ((ms _).diff (ms _))
  have ok : ∀ᵐ x ∂μ, ∀ᶠ p in atTop, (x ∈ E p ↔ x ∈ (∅ : Set Ω)) := by
    filter_upwards [lim] with x h
    filter_upwards [h] with p eq
    simp [E,errors,eq]
  have cv := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    MeasurableSet.empty read ok
  have zero : Tendsto (fun p => μ (E p)) atTop (𝓝 0) := by simpa only [measure_empty] using cv
  have r := (ENNReal.tendsto_toReal_zero_iff (fun p => measure_ne_top μ (E p))).mpr zero
  intro ε pos
  exact (r.eventually_lt_const pos).mono fun _ h => h.le

theorem PrefixLimits.coordinate {ν : ℕ → Measure Tape} [∀ k, IsProbabilityMeasure (ν k)]
    (lim : PrefixLimits ν) (j : ℕ) :
    ∀ᵐ x ∂uniform, ∀ᶠ p : ℕ × ℕ in atTop, sample (ν p.1) x j = sample (ν p.2) x j := by
  have all := ae_all_iff.mpr (fun u : Fin (j+1) → Bool => lim.steady_word (j+1) (extend u))
  filter_upwards [all] with x hit
  filter_upwards [eventually_all.mpr hit] with p same
  let u := fun i : Fin (j+1) => sample (ν p.1) x i.val
  have l : sample (ν p.1) x ∈ word (j+1) (extend u) := fun i h => by simp [extend,u,h]
  exact (l j (by omega)).trans (((same u).mp l) j (by omega)).symm

#print axioms steady_event
#print axioms PrefixLimits.coordinate
end KiwiLean.R404.GPSRoom.Signals
