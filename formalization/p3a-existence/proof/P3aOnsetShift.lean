import P3aNormalizeTranslation

namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- Translation adds exactly the common shift to a positive count's onset.
Counts below that additive shift vanish. -/
theorem translated_onset_iff {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (A : Set ℕ) (a N c : ℕ) (hc : 0 < c) :
    (∀ n ≥ N, repCount w ((fun b : ℕ => b+a) '' A) n = c) ↔
      a*(∑ i,w i) ≤ N ∧ ∀ n ≥ N-a*(∑ i,w i), repCount w A n = c := by
  let S := a*(∑ i,w i)
  let A' := (fun b : ℕ => b+a) '' A
  have he (n : ℕ) : repCount w A n = repCount w A' (n+S) :=
    Nat.card_congr (translateRep w A a n)
  have no (n : ℕ) (hn : n < S) : repCount w A' n = 0 := by
    have H (x : Rep w A' n) : False := by
      have hh (i : ι) : a ≤ x.val i := by
        obtain ⟨b,_,h⟩ := x.property.1 i
        change b+a = x.val i at h
        omega
      have hh' : (∑ i,w i*a) ≤ (∑ i,w i*x.val i) :=
        Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hh i))
      rw [x.property.2,←Finset.sum_mul,Nat.mul_comm] at hh'
      exact (not_le_of_gt hn) hh'
    let := IsEmpty.mk H
    simp [repCount]
  change (∀ n ≥ N, repCount w A' n = c) ↔ S ≤ N ∧ ∀ n ≥ N-S, repCount w A n = c
  constructor
  · intro h
    have hSN : S ≤ N := by
      by_contra! hN
      exact hc.ne' ((h N le_rfl).symm.trans (no N hN))
    exact ⟨hSN,fun n hn => (he n).trans (h _ (by omega))⟩
  · rintro ⟨hSN,h⟩ n hn
    have hS : S ≤ n := hSN.trans hn
    rw [←Nat.sub_add_cancel hS,←he]
    exact h _ (by omega)

#print axioms translated_onset_iff
end KiwiLean.P3a
