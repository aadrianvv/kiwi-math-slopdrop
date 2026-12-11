import KiwiLean.WestDiagonal.WestPrefixCriterion
import Mathlib.Data.List.TakeWhile

namespace KiwiLean.Wave56_7

theorem highPrefix_nodup (b : ℕ) {w : List ℕ} (hN : w.Nodup) :
    (highPrefix b w).Nodup :=
  (List.takeWhile_sublist _).nodup (westKeep_nodup b w hN)

theorem highPrefix_length_range {n : ℕ} {w : List ℕ} (h : w.Perm (List.range' 1 n)) (b : ℕ) :
    (highPrefix b w).length ≤ n-b := by
  have HN : w.Nodup := h.nodup_iff.mpr (List.nodup_range')
  have H : highPrefix b w ⊆ List.range' (b+1) (n-b) := by
    intro a ha
    have H₁ : decide (a ≠ b) = true := List.mem_takeWhile_imp (p:=fun x : ℕ => decide (x ≠ b)) ha
    have H₂ := westKeep_mem.mp ((List.takeWhile_sublist (fun x : ℕ => decide (x ≠ b))).subset ha)
    have H₃ := List.mem_range'_1.mp (h.mem_iff.mp H₂.1)
    have HH : a ≠ b := of_decide_eq_true H₁
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  have H' := List.Nodup.length_le_of_subset (highPrefix_nodup b HN) H
  simpa using H'

theorem exact_west_sort_prefixes {n k : ℕ} {w : List ℕ} (h : w.Perm (List.range' 1 n)) :
    (westStackSort^[k]) w = List.range' 1 n ↔
      ∀ b ∈ w, ¬ PreFlushSurvives k (highPrefix b w) := by
  have hN := h.nodup_iff.mpr List.nodup_range'
  have H := (westStackSort_iterate_perm k w hN).trans h
  have hPair : ((westStackSort^[k]) w).Pairwise (· < ·) ↔
      ((westStackSort^[k]) w) = List.range' 1 n := by
    constructor
    · intro hp
      exact List.Perm.eq_of_pairwise (le:=(· < ·)) (by intro a b _ _ h₁ h₂; omega)
        hp (List.pairwise_lt_range' 1) H
    · intro he
      simp only [he]
      exact List.pairwise_lt_range' 1
  rw [← hPair, sorted_after_passes_iff _ _ hN]
  simp [PreFlushSurvives]

/-- At the n−4 cutoff, a failure is witnessed by a larger key remaining
before one of 1, 2, 3. The truncated prefix test is exact. -/
theorem west_n_minus_four_failure_iff {n : ℕ} {w : List ℕ}
    (h : w.Perm (List.range' 1 n)) :
    (westStackSort^[n-4]) w ≠ List.range' 1 n ↔
      ∃ b ∈ w, b ≤ 3 ∧ PreFlushSurvives (n-4) (highPrefix b w) := by
  classical
  have hN := h.nodup_iff.mpr List.nodup_range'
  rw [ne_eq, exact_west_sort_prefixes h]
  push Not
  constructor
  · rintro ⟨b,hb,hS⟩
    have H₁ := hS.length_gt (highPrefix_nodup b hN)
    have H₂ := highPrefix_length_range h b
    exact ⟨b,hb,by omega,hS⟩
  · rintro ⟨b,hb,_,hS⟩
    exact ⟨b,hb,hS⟩

theorem west_n_minus_four_prefix_cases {n b : ℕ} (hn : 7 ≤ n) {w : List ℕ}
    (h : w.Perm (List.range' 1 n)) (hb : b ∈ w) :
    let l := highPrefix b w
    PreFlushSurvives (n-4) l ↔
      (n-4 < l.length ∧ StableEnd l) ∨
      (n-4 ≤ (westPreFlush l).length ∧ StableEnd (westPreFlush l)) ∨
      ((westPreFlush l).length = n-4+1 ∧ (westPreFlush (westPreFlush l)).length = n-4-1 ∧
        StableEnd (westPreFlush (westPreFlush l))) := by
  have hN := h.nodup_iff.mpr List.nodup_range'
  have hB := List.mem_range'_1.mp (h.mem_iff.mp hb)
  have hL := highPrefix_length_range h b
  exact preFlushSurvives_three (by omega) (highPrefix_nodup b hN) (by omega)

#print axioms west_n_minus_four_failure_iff
#print axioms west_n_minus_four_prefix_cases
end KiwiLean.Wave56_7
