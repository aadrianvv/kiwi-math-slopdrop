import KiwiLean.P5a.LatticeTrial
import KiwiLean.P5a.LaunchStop

/-! Aggregate the variable-length return event over possible launch
times. Only one event per selected crossing will be used. -/
namespace KiwiLean.P5a.Crossing.Dual.LatticeHit
open MeasureTheory Set Local Launch Filter
open scoped Function
noncomputable section

def winner (R h : ℝ) (N k : ℕ) (w : ℕ → Bool) : Set Tape :=
  ⋃ j : ℕ, ⋃ m : ℕ, trial (start R (R/5) N k w j) R (R/5) N k j w (Ico 0 h) m

variable {R M h : ℝ} {N k : ℕ} {w : ℕ → Bool}
  {π : Measure Proposal} [IsProbabilityMeasure π]

theorem winner_meas (R h : ℝ) (N k : ℕ) (w : ℕ → Bool) :
    MeasurableSet (winner R h N k w) :=
  MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun m ↦
    trial_meas R _ N k w measurableSet_Ico m j

theorem winner_data {ω : Tape} (hw : ω ∈ winner R h N k w) :
    ω ∈ spells R N w ∧ ∃ i, ω ∈ hit R N k (Ico 0 h) i := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp hw
  obtain ⟨m,hm⟩ := mem_iUnion.mp hj
  exact ⟨hm.2,j+1+m,hm.1.2⟩

theorem winner_chance (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R)
    (hM : M ≤ R/5) (hm : 0 < π.real (near M)) (hb : Returns π h R (R/5)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N k : ℕ) (w : ℕ → Bool), w k = true →
      c * (source π).real (selected R (R/5) N k w) ≤ (source π).real (winner R h N k w) := by
  obtain ⟨T,a,ha,hl⟩ := hb
  refine ⟨a / ((T:ℝ)+1) * (π.real (near M)/2),by positivity,?_⟩
  intro N k w hu
  let S (j : ℕ) := start R (R/5) N k w j ∩ spells R N w
  let U (j : ℕ) := ⋃ m : ℕ, trial (start R (R/5) N k w j) R (R/5) N k j w (Ico 0 h) m
  have hd : Pairwise (Disjoint on U) := by
    refine disjoint_shards (R := R) (d := R/5) (N := N) (k := k) (w := w) ?_
    intro j ω hj
    obtain ⟨m,h'⟩ := mem_iUnion.mp hj
    exact h'.1.1.1
  have hU (j : ℕ) : MeasurableSet (U j) :=
    MeasurableSet.iUnion fun m ↦ trial_meas R _ N k w measurableSet_Ico m j
  exact sum_compare (source π) (S := S) hd hU (by positivity)
    (fun j ↦ return_trial hp hr hu hM (by linarith) (start_early R (R/5) N k w j)
      (fun _ hw ↦ hw) ha hl)

#print axioms winner_chance
end
end KiwiLean.P5a.Crossing.Dual.LatticeHit
