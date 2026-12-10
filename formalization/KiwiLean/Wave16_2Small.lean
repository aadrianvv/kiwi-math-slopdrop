module

public import KiwiLean.Wave16_2Core

import Mathlib.GroupTheory.Perm.Closure

/-! The three small odd instances at overlap two, checked on the actual
prefix-reversal permutations. -/

@[expose] public section
namespace KiwiLean.Wave16_2

open Equiv Perm

private theorem small_prime_case {n m k : ℕ} (hn : n.Prime) (σ : Equiv.Perm (Fin n))
    (hσ : σ ∈ group n m k) (z x y : Fin n)
    (horbit : ∀ u : Fin n, ∃ i : Fin n, (σ ^ i.val) z = u)
    (hmove : ∀ u : Fin n, σ u ≠ u)
    (hxy : x ≠ y) (hswap : swap x y ∈ group n m k) :
    group n m k = ⊤ := by
  have hc : σ.IsCycle := by
    refine ⟨z, hmove z, fun u _ => ?_⟩
    obtain ⟨i, hi⟩ := horbit u
    exact ⟨(i.val:ℤ), by simpa only [zpow_natCast] using hi⟩
  have hs : σ.support = Finset.univ := by
    ext u
    simp [mem_support, hmove]
  have hτ : (swap x y).IsSwap := ⟨x, y, hxy, rfl⟩
  have hfull := closure_prime_cycle_swap (by simpa only [Fintype.card_fin] using hn) hc hs hτ
  have hle : Subgroup.closure ({σ, swap x y} : Set (Equiv.Perm (Fin n))) ≤ group n m k := by
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact hσ
    · exact hswap
  exact top_unique (hfull ▸ hle)

/-- The order-five (t=2) group. -/
theorem t2_group_5_4_3 : group 5 4 3 = ⊤ := by
  have hp := (group 5 4 3).mul_mem (revN_mem 5 4 3) (revM_mem 5 4 3)
  have heq : rev 5 3 = swap 0 2 := by decide +kernel
  exact small_prime_case (by decide) _ hp 0 0 2
    (by decide +kernel) (by decide +kernel) (by decide)
    (heq ▸ revK_mem 5 4 3)

/-- The order-seven (t=2) group with prefix length six. -/
theorem t2_group_7_6_3 : group 7 6 3 = ⊤ := by
  have hp := (group 7 6 3).mul_mem (revN_mem 7 6 3) (revM_mem 7 6 3)
  have heq : rev 7 3 = swap 0 2 := by decide +kernel
  exact small_prime_case (by decide) _ hp 0 0 2
    (by decide +kernel) (by decide +kernel) (by decide)
    (heq ▸ revK_mem 7 6 3)

/-- The order-seven (t=2) group with prefix length five. -/
theorem t2_group_7_5_4 : group 7 5 4 = ⊤ := by
  let P := rev 7 7 * rev 7 5
  let U := P^2 * rev 7 4
  let G := group 7 5 4
  have hp : P ∈ G := G.mul_mem (revN_mem 7 5 4) (revM_mem 7 5 4)
  have hu : U ∈ G := G.mul_mem (G.pow_mem hp 2) (revK_mem 7 5 4)
  have hτ : U * rev 7 5 * rev 7 4 * rev 7 7 * rev 7 4 ∈ G :=
    G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem hu (revM_mem 7 5 4)) (revK_mem 7 5 4))
      (revN_mem 7 5 4)) (revK_mem 7 5 4)
  have heq : U * rev 7 5 * rev 7 4 * rev 7 7 * rev 7 4 = swap 2 3 := by decide +kernel
  exact small_prime_case (by decide) U hu 0 2 3
    (by decide +kernel) (by decide +kernel) (by decide) (heq ▸ hτ)

/-- Every odd order below nine with overlap two is one of the three
explicitly checked groups. -/
theorem t2_small {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hmn : m < n)
    (ht : m+k=n+2) (hn : Odd n) (hsmall : n<9) : group n m k = ⊤ := by
  obtain ⟨q,hq⟩ := hn
  have hc : (n=5 ∧ m=4 ∧ k=3) ∨ (n=7 ∧ m=6 ∧ k=3) ∨ (n=7 ∧ m=5 ∧ k=4) := by omega
  rcases hc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact t2_group_5_4_3
  · exact t2_group_7_6_3
  · exact t2_group_7_5_4

#print axioms t2_small

end KiwiLean.Wave16_2
