module

public import KiwiLean.P16a.MiddleGraph

/-! The finite alternative for the middle exponent regime. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Bicycle
open scoped Nat.Prime

/-- Deleting labels preserves the factor bounds and the encoding of the endpoints. -/
theorem MiddleGraph.restrict {A B : Finset ℕ} {n U : ℕ} {a b : ℕ → ℕ}
    (H : MiddleGraph A n U a b) (hB : B ⊆ A) : MiddleGraph B n U a b where
  bound := hB.trans H.bound
  cutoff := H.cutoff
  eq x hx := H.eq x (hB hx)
  ordinary x hx := H.ordinary x (hB hx)
  terminal x hx := H.terminal x (hB hx)

/-- Either at least s terms have only small prime factors, or after deleting
those terms the graph of large factors has a subfamily of excess 2s on at
most twice the prime count at the square root cutoff plus 2s vertices. -/
theorem middle_split_prime {A : Finset ℕ} {n t s U : ℕ}
    (hA : A ⊆ Icc 1 n) (ha : A.card = π n + t) (ht : 3*s ≤ t)
    (hu : U ≤ n.sqrt) (hn : n ≤ U^3) (hs : 0 < s) :
    (∃ E ⊆ A, s ≤ E.card ∧ ∀ x ∈ E, x.primeFactors ⊆ Nat.primesLE U) ∨
    ∃ A' ⊆ A, ∃ x y, MiddleGraph A' n U x y ∧
      (vertices x y A').card ≤ 2*π n.sqrt + 2*s ∧ (vertices x y A').card + 2*s ≤ A'.card := by
  let E := supported A (Nat.primesLE U)
  have he : E ⊆ A := filter_subset _ _
  rcases le_or_gt s E.card with h | h
  · exact Or.inl ⟨E,he,h,fun _ hx => (mem_supported.mp hx).2⟩
  let D := A \ E
  have hd : D ⊆ A := sdiff_subset
  have hne (x) (hx : x ∈ D) : (x.primeFactors \ Nat.primesLE U).Nonempty := by
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨p,hp,hp'⟩ := not_subset.mp (show ¬x.primeFactors ⊆ Nat.primesLE U from
      fun hm => hx' (mem_supported.mpr ⟨hx,hm⟩))
    exact ⟨p,mem_sdiff.mpr ⟨hp,hp'⟩⟩
  obtain ⟨x,y,H⟩ := exists_middle_graph (hd.trans hA) hu hn hne
  have hsub : vertices x y D ⊆ Nat.primesLE n := by
    rw [H.vertices_eq Subset.rfl]
    exact sdiff_subset.trans (biUnion_subset.mpr fun _ hx => primeFactors_subset hA (hd hx))
  have hv := (card_le_card hsub).trans_eq (Nat.primesLE_card_eq_primeCounting n)
  have hsize : D.card + E.card = A.card := card_sdiff_add_card_eq_card he
  have hex : (vertices x y D).card + 2*s ≤ D.card := by
    have hg : E.card ≤ s - 1 := (Nat.le_sub_iff_add_le hs).mpr h
    omega
  obtain ⟨B,hB,hcard,hbound,_⟩ := H.reduce_prime hex
  exact Or.inr ⟨B,hB.trans hd,x,y,H.restrict hB,hbound,hcard.ge⟩

/-- Either at least s terms have only small prime factors, or after deleting
those terms the graph of large factors has a subfamily of excess 2s on at
most twice the square root cutoff plus 2s vertices. -/
theorem middle_split {A : Finset ℕ} {n t s U : ℕ}
    (hA : A ⊆ Icc 1 n) (ha : A.card = π n + t) (ht : 3*s ≤ t)
    (hu : U ≤ n.sqrt) (hn : n ≤ U^3) (hs : 0 < s) :
    (∃ E ⊆ A, s ≤ E.card ∧ ∀ x ∈ E, x.primeFactors ⊆ Nat.primesLE U) ∨
    ∃ A' ⊆ A, ∃ x y, MiddleGraph A' n U x y ∧
      (vertices x y A').card ≤ 2*n.sqrt + 2*s ∧ (vertices x y A').card + 2*s ≤ A'.card := by
  rcases middle_split_prime hA ha ht hu hn hs with h | ⟨F,hF,a,b,H,hv,he⟩
  · exact Or.inl h
  · have := MiddleGraph.count_le_cutoff n.sqrt
    exact Or.inr ⟨F,hF,a,b,H,by omega,he⟩

end KiwiLean.P16a
