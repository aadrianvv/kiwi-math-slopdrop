import KiwiLean.R399.LayeredReach

/-! R399: bounded-length replacement of edges gives linear distortion
of finite closed balls. This is the reachability step in the reduction
of Drabik et al., Theorem 5.1, from partition width to merge-width. -/

open Finset
open scoped Classical

namespace KiwiLean.R399

variable {V : Type*} [DecidableEq V]

theorem closedReach_step (N : V → Finset V) (x : V) (j : ℕ) :
    closedReach N x j ⊆ closedReach N x (j+1) := by
  intro y hy
  exact mem_biUnion.mpr ⟨y,hy,mem_insert_self _ _⟩

theorem closedReach_trans (N : V → Finset V) (x y z : V) (a b : ℕ)
    (hy : y ∈ closedReach N x a) (hz : z ∈ closedReach N y b) :
    z ∈ closedReach N x (a+b) := by
  induction b generalizing z with
  | zero =>
    have e : z = y := mem_singleton.mp hz
    subst z; simpa only [Nat.add_zero] using hy
  | succ b ih =>
    obtain ⟨s,hs,hz'⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨s,ih s hs,hz'⟩

theorem closedReach_of_local_replacement (A B : V → Finset V) (C : ℕ)
    (replacement : ∀ x y, y ∈ A x → y ∈ closedReach B x C) (x : V) (r : ℕ) :
    closedReach A x r ⊆ closedReach B x (C*r) := by
  induction r with
  | zero => simp [closedReach]
  | succ r ih =>
    intro y hy
    obtain ⟨z,hz,hy'⟩ := mem_biUnion.mp hy
    have move : y ∈ closedReach B z C := by
      rcases mem_insert.mp hy' with h|h
      · subst y
        have hmono : Monotone (closedReach B z) := monotone_nat_of_le_succ (closedReach_step B z)
        exact hmono (Nat.zero_le C) (mem_singleton_self z)
      · exact replacement z y h
    simpa only [Nat.mul_succ] using closedReach_trans B x z y (C*r) C (ih hz) move

#print axioms closedReach_of_local_replacement

end KiwiLean.R399
