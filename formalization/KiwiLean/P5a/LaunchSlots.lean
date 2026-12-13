import KiwiLean.P5a.LaunchAveraging

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

open scoped Classical

variable {T : ℕ} {δ K D : ℝ}

/-- The sign-word witnesses need not be measurably chosen. Only the
pooled trial events are measured; slots are a pointwise certificate. -/
theorem pooled_slots (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R)
    (r : Sheet R δ K D N T) :
    ∀ᵐ ω ∂source π, ∃ (S : Finset ℕ) (t : ℕ → ℕ → ℕ), (S.card : ℝ) ≤ D ∧
      (∀ i < N, ∀ q < T, ω ∈ pooled r (N-1-i) q → i ∈ S ∧ t i q < time R N ω) ∧
      ∀ i j, i < j → j < N → ∀ q < T, ∀ s < T,
        ω ∈ pooled r (N-1-i) q → ω ∈ pooled r (N-1-j) s →
        t i q < t j s ∧ walk (output R N ω) (t i q) ≤ walk (output R N ω) (t j s) := by
  filter_upwards [complete_words hp hr N,terminates hp hr N,ae_all_iff.mpr (live_slot hp)]
    with ω hw ht hl
  obtain ⟨w,hs,hu⟩ := hw
  let S := (Finset.range N).filter (fun i => N-1-i ∈ (r w).S)
  have hcard : S.card ≤ (r w).S.card := by
    refine Finset.card_le_card_of_injOn (fun i => N-1-i) ?_ ?_
    · exact fun _ hi => (Finset.mem_filter.mp hi).2
    · intro i hi j hj he
      have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      change N-1-i = N-1-j at he
      omega
  have he (k q : ℕ) : ∃ j : ℕ, ω ∈ pooled r k q →
      k ∈ (r w).S ∧ ω ∈ hit R N k ((r w).binSet k) j := by
    by_cases h : ω ∈ pooled r k q
    · obtain ⟨v,hv⟩ := mem_iUnion.mp h
      obtain ⟨hk,hw,j,hj⟩ := (r v).trial_witness hv
      have heq := hu v hw
      subst v
      exact ⟨j,fun _ => ⟨hk,hj⟩⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose j hj using he
  let t (i q : ℕ) := ticket R N (j (N-1-i) q) ω
  refine ⟨S,t,(Nat.cast_le.mpr hcard).trans (r w).size,?_,?_⟩
  · intro i hi q _ hh
    obtain ⟨hk,hk'⟩ := hj _ _ hh
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hk⟩,(hit_align hr hl ht hs hk').1⟩
  · intro i l hil hl' q _ s _ hi hv
    obtain ⟨hk,hk'⟩ := hj _ _ hi
    obtain ⟨hm,hm'⟩ := hj _ _ hv
    have hu' : N-1-l < N-1-i := by omega
    refine ⟨order_hits hr hl hu' hk' hm',?_⟩
    have ha := (hit_align hr hl ht (w := expand w) hs hk').2.2
    have hb := (hit_align hr hl ht (w := expand w) hs hm').2.1
    have ho := (r w).order _ hk _ hm hu'
    unfold t
    linarith only [ha,hb,ho]

end
end KiwiLean.P5a.Crossing.Dual.Launch