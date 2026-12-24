import KiwiLean.P5e.TimeAddress

/-! Prefix tests on the finite address agree with the corresponding
normalized node tests on the infinite lineage. -/
namespace KiwiLean.P5e.Pieces.Calendar
open Finset Branching
noncomputable section

variable {ι : Type*}

theorem follows_snoc {next : List ι → Finset ι} {p s : List ι} {a : ι}
    (hs : follows next p s) (ha : a ∈ next (p ++ s)) : follows next p (s ++ [a]) := by
  induction s generalizing p with
  | nil => exact ⟨by simpa using ha,trivial⟩
  | cons i s ih =>
    rw [follows] at hs
    exact ⟨hs.1,ih hs.2 (by simpa using ha)⟩

theorem mask_snoc (large : List ι → Bool) (p s : List ι) (a : ι)
    {j : ℕ} (hj : j < s.length) :
    nodeMask large p (s ++ [a]) j = nodeMask large p s j := by
  induction s generalizing p j with
  | nil => simp at hj
  | cons i s ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih _ (Nat.lt_of_succ_lt_succ hj)

theorem mask_last (large : List ι → Bool) (p s : List ι) (a : ι) :
    nodeMask large p (s ++ [a]) s.length = large (p ++ s) := by
  induction s generalizing p with
  | nil => simp [nodeMask]
  | cons i s ih =>
    rw [List.cons_append,List.length_cons,nodeMask,ih]
    simp

theorem mask_trail {N : ℕ} (large : List (Fin N) → Bool) (u : ℕ → Fin N)
    (n j : ℕ) (hj : j < n) :
    nodeMask large [] (trail u n) j = large (trail u j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [trail]
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with h | h
    · subst j
      simpa only [trail_length,List.nil_append] using mask_last large [] (trail u n) (u n)
    exact (mask_snoc large [] (trail u n) (u n) (j := j) (by rwa [trail_length])).trans (ih h)

#print axioms mask_trail
end
end KiwiLean.P5e.Pieces.Calendar