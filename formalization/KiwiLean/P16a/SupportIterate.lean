module

public import KiwiLean.P16a.SupportPadding

/-! Exact-size padding by iterating the small-witness construction. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset
open scoped Nat.Prime

variable {L r d y n k : ℕ}

/-- Repeatedly take disjoint subfamilies with positive surplus until their
union has more than r members. After i steps there are at most i L members
and the surplus is at least i, since intersecting supports only help. -/
theorem iterate_surplus {α β : Type} [DecidableEq α] [DecidableEq β]
    (supp : α → Finset β) {A : Finset α} (hL : L^2 ≤ r)
    (hstep : ∀ B ⊆ A, A.card ≤ B.card + r →
      ∃ X ⊆ B, X.card ≤ L ∧ (X.biUnion supp).card < X.card) :
    ∃ Y ⊆ A, r < Y.card ∧ Y.card ≤ r+L ∧ (Y.biUnion supp).card ≤ r := by
  have build (j : ℕ) (hj : j ≤ r+1) :
      ∃ Y ⊆ A, j ≤ Y.card ∧ Y.card ≤ r+L ∧
        ∃ i : ℕ, Y.card ≤ i*L ∧ (Y.biUnion supp).card + i ≤ Y.card := by
    induction j with
    | zero => exact ⟨∅,empty_subset _,by simp,by simp,0,by simp,by simp⟩
    | succ j ih =>
      obtain ⟨Y,hY,hjY,hu,i,hc,hs⟩ := ih (by omega)
      by_cases h : j < Y.card
      · exact ⟨Y,hY,h,hu,i,hc,hs⟩
      have hB := card_sdiff_add_card_eq_card hY
      obtain ⟨X,hX,hx,hxs⟩ := hstep (A \ Y) sdiff_subset (by omega)
      have hd : Disjoint Y X := disjoint_sdiff.mono_right hX
      have he := card_union_of_disjoint hd
      refine ⟨Y ∪ X,union_subset hY (hX.trans sdiff_subset),by omega,by omega,i+1,?_,?_⟩
      · rw [Nat.succ_mul, he]
        exact Nat.add_le_add hc hx
      · rw [union_biUnion]
        have := card_union_le (Y.biUnion supp) (X.biUnion supp)
        omega
  obtain ⟨Y,hY,hj,hu,i,hc,hs⟩ := build (r+1) le_rfl
  have hi : L < i := by
    by_contra! h
    rw [sq] at hL
    have := hc.trans ((Nat.mul_le_mul_right L h).trans hL)
    omega
  exact ⟨Y,hY,hj,hu,by omega⟩

variable {A : Finset ℕ}

/-- The final overshoot is absorbed by the surplus of the chosen pieces.
No lower bound on the number of large primes is needed in this case. -/
theorem witness_iterate (hL : L^2 ≤ r)
    (hstep : ∀ B ⊆ A, A.card ≤ B.card + r →
      ∃ X ⊆ B, X.card ≤ L ∧ (X.biUnion Nat.primeFactors).card < X.card) :
    Witness A r := by
  obtain ⟨Y,hY,hy,_,hs⟩ := iterate_surplus Nat.primeFactors hL hstep
  obtain ⟨Z,hZ,hz⟩ := exists_subset_card_eq hy
  exact witness_iff.mpr ⟨Z,hZ.trans hY,hz,
    (card_le_card (biUnion_subset.mpr fun x hx p hp ↦
      mem_biUnion.mpr ⟨x,hZ hx,hp⟩)).trans hs⟩

/-- On the lower side of the square root the integer hyperbola cutoff
recovers the initial small-prime threshold exactly. -/
lemma div_cutoff (hy : 0 < y) (hs : y ≤ n.sqrt) :
    0 < n/y ∧ n/(n/y) = y := by
  have h := (Nat.le_div_iff_mul_le hy).mpr (Nat.le_sqrt.mp hs)
  have hp := hy.trans_le h
  have hm := Nat.div_add_mod n y
  have hl := Nat.mod_lt n hy
  refine ⟨hp,le_antisymm ?_ ((Nat.le_div_iff_mul_le hp).mpr (by omega))⟩
  rw [Nat.div_le_iff_le_mul hp]
  omega

/-- Use a large-prime witness per extra prime when enough large primes
occur. If they are scarce, use repeated selection instead. -/
theorem witness_dichotomy (hA : A ⊆ Icc 1 n) (hy : 0 < y) (hs : y ≤ n.sqrt)
    (hL : L^2 ≤ r)
    (hsmall : ∃ X ⊆ A, (X.biUnion Nat.primeFactors).card + π y < X.card ∧ X.card ≤ r)
    (hstep : (A.biUnion Nat.primeFactors \ Nat.primesLE (n/y)).card < r →
      ∀ B ⊆ A, A.card ≤ B.card + r →
      ∃ X ⊆ B, X.card ≤ L ∧ (X.biUnion Nat.primeFactors).card < X.card) :
    Witness A r := by
  rcases lt_or_ge (A.biUnion Nat.primeFactors \ Nat.primesLE (n/y)).card r with h | h
  · exact witness_iterate hL (hstep h)
  obtain ⟨X,hX,hp,hx⟩ := hsmall
  obtain ⟨hy',he⟩ := div_cutoff hy hs
  rw [← he] at hp
  exact pad_subfamily hA hy' hX hp hx h

/-- In the scarce case the number of primes above the square root used by
any remaining subfamily is bounded by the same π(n/y)+r. -/
lemma few_huge_primes {B : Finset ℕ} (hB : B ⊆ A)
    (h : (A.biUnion Nat.primeFactors \ Nat.primesLE (n/y)).card < r) :
    (B.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt).card < π (n/y) + r := by
  have hu : B.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt ⊆
      Nat.primesLE (n/y) ∪ A.biUnion Nat.primeFactors \ Nat.primesLE (n/y) := by
    intro p hp
    by_cases h' : p ∈ Nat.primesLE (n/y)
    · exact mem_union_left _ h'
    obtain ⟨x,hx,hpx⟩ := mem_biUnion.mp (mem_sdiff.mp hp).1
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,hB hx,hpx⟩,h'⟩)
  have hh := (card_le_card hu).trans (card_union_le _ _)
  rw [Nat.primesLE_card_eq_primeCounting] at hh
  omega

/-- The variant in which the auxiliary selection argument requires d
integers in excess of the number of distinct primes above the square root. -/
theorem witness_dichotomy_of_many (hA : A ⊆ Icc 1 n) (hy : 0 < y) (hs : y ≤ n.sqrt)
    (hL : L^2 ≤ r) (ha : π (n/y) + 2*r + d ≤ A.card)
    (hsmall : ∃ X ⊆ A, (X.biUnion Nat.primeFactors).card + π y < X.card ∧ X.card ≤ r)
    (hstep : ∀ B ⊆ A, (B.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt).card + d ≤ B.card →
      ∃ X ⊆ B, X.card ≤ L ∧ (X.biUnion Nat.primeFactors).card < X.card) :
    Witness A r := by
  refine witness_dichotomy hA hy hs hL hsmall fun h B hB hb ↦ hstep B hB ?_
  have := few_huge_primes hB h
  omega

/-- A common exact witness size from a surplus estimate at the target
density and an auxiliary estimate in the high-excess case. -/
theorem forces_dichotomy (hy : 0 < y) (hs : y ≤ n.sqrt) (hL : L^2 ≤ r)
    (hk : π (n/y) + 2*r + d ≤ k)
    (hsmall : ∀ A ⊆ Icc 1 n, A.card = k →
      ∃ X ⊆ A, (X.biUnion Nat.primeFactors).card + π y < X.card ∧ X.card ≤ r)
    (hstep : ∀ B ⊆ Icc 1 n, (B.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt).card + d ≤
      B.card → ∃ X ⊆ B, X.card ≤ L ∧ (X.biUnion Nat.primeFactors).card < X.card) :
    Forces k n r := by
  intro A hA ha
  exact witness_dichotomy_of_many hA hy hs hL (hk.trans_eq ha.symm) (hsmall A hA ha)
    (fun B hB ↦ hstep B (hB.trans hA))

end KiwiLean.P16a
