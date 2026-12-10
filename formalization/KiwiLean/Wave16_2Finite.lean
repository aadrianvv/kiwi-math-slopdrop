module

public import KiwiLean.Wave16_2Core

import Mathlib.GroupTheory.Perm.Closure

/-! The four prime-degree exceptions in the odd-boundary argument. Each
actual prefix-reversal group contains a checked full cycle and a checked
transposition. -/

@[expose] public section
namespace KiwiLean.Wave16_2

open Equiv Perm

private def selectedRev (n m k : ℕ) (i : Fin 3) : Equiv.Perm (Fin n) :=
  if i.val = 0 then rev n n else if i.val = 1 then rev n m else rev n k

private theorem selectedRev_mem (n m k : ℕ) (i : Fin 3) :
    selectedRev n m k i ∈ group n m k := by
  unfold selectedRev
  split_ifs
  · exact revN_mem n m k
  · exact revM_mem n m k
  · exact revK_mem n m k

private def reversalWord (n m k : ℕ) (w : List (Fin 3)) : Equiv.Perm (Fin n) :=
  (w.map (selectedRev n m k)).prod

private theorem reversalWord_mem (n m k : ℕ) (w : List (Fin 3)) :
    reversalWord n m k w ∈ group n m k := by
  induction w with
  | nil => exact (group n m k).one_mem
  | cons i w ih =>
      exact (group n m k).mul_mem (selectedRev_mem n m k i) ih

private theorem checked_prime_case {n m k : ℕ} (hprime : n.Prime)
    (z x y : Fin n) (w : List (Fin 3)) (p : ℕ)
    (horbit : ∀ u : Fin n, ∃ i : Fin n, (comm n m k ^ i.val) z = u)
    (hmove : ∀ u : Fin n, comm n m k u ≠ u)
    (hxy : x ≠ y) (hswap : reversalWord n m k w ^ p = swap x y) :
    group n m k = ⊤ := by
  have hc : IsCycle (comm n m k) := by
    refine ⟨z, hmove z, fun u _ => ?_⟩
    obtain ⟨i, hi⟩ := horbit u
    exact ⟨(i.val : ℤ), by simpa only [zpow_natCast] using hi⟩
  have hs : (comm n m k).support = Finset.univ := by
    ext u
    simp [mem_support, hmove]
  have hτ : IsSwap (swap x y) := ⟨x,y,hxy,rfl⟩
  have hfull := closure_prime_cycle_swap (by simpa only [Fintype.card_fin] using hprime)
    hc hs hτ
  have hτmem : swap x y ∈ group n m k :=
    hswap ▸ ((group n m k).pow_mem (reversalWord_mem n m k w) p)
  have hle : Subgroup.closure ({comm n m k, swap x y} : Set (Equiv.Perm (Fin n))) ≤
      group n m k := by
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact comm_mem n m k
    · exact hτmem
  exact top_unique (hfull ▸ hle)

set_option maxRecDepth 10000 in
/-- Boundary case `(n,a)=(11,5)`. -/
theorem exceptional_11_5 : group 11 6 4 = ⊤ :=
  checked_prime_case (by decide) 0 3 4 [0,1,2,0,1,2,1] 7
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
/-- Boundary case `(n,a)=(23,5)`. -/
theorem exceptional_23_5 : group 23 18 4 = ⊤ :=
  checked_prime_case (by decide) 0 21 22
    [1,0,1,0,2,1,0,1,2,0,1,0,2,1,2,1,0,1,2,1,2,1,2,0,2,1,0,2,1,0,2,0,2,0,1,0]
    15 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
/-- Boundary case `(n,a)=(23,7)`. -/
theorem exceptional_23_7 : group 23 16 6 = ⊤ :=
  checked_prime_case (by decide) 0 5 6
    [0,1,0,1,0,1,0,2,1,2,0,2,0,2,0,1,2,0,1]
    15 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
/-- Boundary case `(n,a)=(23,11)`. -/
theorem exceptional_23_11 : group 23 12 10 = ⊤ :=
  checked_prime_case (by decide) 0 9 20 [2,0,1,2,0,1,0,1,0,1,2,0,1,2,1,2,1,0]
    11 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

/-- The four exceptional parameter pairs all generate their symmetric groups. -/
theorem exceptional_groups {n a : ℕ}
    (h : (n=11 ∧ a=5) ∨ (n=23 ∧ a=5) ∨ (n=23 ∧ a=7) ∨ (n=23 ∧ a=11)) :
    group n (n-a) (a-1) = ⊤ := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact exceptional_11_5
  · exact exceptional_23_5
  · exact exceptional_23_7
  · exact exceptional_23_11

#print axioms exceptional_groups

end KiwiLean.Wave16_2
