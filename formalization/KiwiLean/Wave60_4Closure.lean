import KiwiLean.Wave60_4Orbits

namespace KiwiLean.Wave60_4

open Function Filter
open KiwiLean.Wave60_4Orbits

theorem periodic_iff_not_zero_tail {d x : ℕ} (he : Even d) :
    (∃ p > 0, (F d)^[p] x = x) ↔ ¬∃ j, x = (F d)^[j] 0 := by
  constructor
  · intro hperiod hzero
    rcases classify_even_seed he with h | h
    · obtain ⟨p, hp, hper⟩ := hperiod
      obtain ⟨B, hB⟩ := periodic_bounded hp hper
      obtain ⟨n, hn⟩ := (tendsto_atTop.1 h.2 (B + 1)).exists
      have := hB n
      omega
    · exact h.1 hzero
  · intro hzero
    rcases classify_even_seed he with h | h
    · exact (hzero h.1).elim
    · exact h.2

theorem wave60_4_ranked_closure :
    Tendsto (fun n => (F 6)^[n] 0) atTop atTop ∧
    (∀ d : ℕ, Tendsto (fun n => (F d)^[n] 0) atTop atTop ↔ Even d) ∧
    (∀ d : ℕ, Odd d → ∀ n : ℕ, (F d)^[n] 0 = min n d) ∧
    (∀ {d x : ℕ}, Even d →
      ((∃ p > 0, (F d)^[p] x = x) ↔ ¬∃ j, x = (F d)^[j] 0)) ∧
    (∀ {d x : ℕ}, Even d →
      ((¬∃ B : ℕ, ∀ n, (F d)^[n] x ≤ B) ↔ ∃ j, x = (F d)^[j] 0)) := by
  refine ⟨divisor_six_zero_orbit_diverges, fun d => zero_orbit_diverges_iff_even (d := d), ?_, ?_, ?_⟩
  · intro d hd n
    exact odd_zero_orbit hd n
  · intro d x he
    exact periodic_iff_not_zero_tail he
  · intro d x he
    exact unbounded_iff_zero_tail he

#print axioms periodic_iff_not_zero_tail
#print axioms wave60_4_ranked_closure

end KiwiLean.Wave60_4
