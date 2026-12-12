module

public import KiwiLean.SpeyerP2bcSupport.FreeCorrectionZero

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Polynomial
open scoped BigOperators Classical Polynomial

noncomputable def unfilteredQuotientNumerator {n : ℕ} (M : Matroid (Fin (n+1)))
    (s : FinOrder (n+1)) (z : Fin (n+1) → ℝ) : ℝ[X] :=
  ∏ j, poly_quotientFactor (z (s j)) (orderBasisFlag M s j) false

theorem unfilteredQuotientNumerator_insert_last {n : ℕ} (M : Matroid (Fin (n+1)))
    (s : FinOrder (n+1)) (z : Fin (n+1) → ℝ) :
    unfilteredQuotientNumerator M s z =
      if orderBasisFlag M s (Fin.last n) = true then filteredQuotientNumerator M s z
      else insertQuotientRoot (z (s (Fin.last n))) (filteredQuotientNumerator M s z) := by
  let f (i : Fin (n+1)) := poly_quotientFactor (z (s i)) (orderBasisFlag M s i) false
  let g (i : Fin (n+1)) := poly_quotientFactor (z (s i)) (orderBasisFlag M s i) (decide (i.val=n))
  unfold unfilteredQuotientNumerator filteredQuotientNumerator
  change (∏ i,f i) = if _ then (∏ i,g i) else insertQuotientRoot _ (∏ i,g i)
  rw [←Finset.mul_prod_erase Finset.univ f (Finset.mem_univ (Fin.last n)),
    ←Finset.mul_prod_erase Finset.univ g (Finset.mem_univ (Fin.last n))]
  have H : (∏ i ∈ Finset.univ.erase (Fin.last n), f i) = ∏ i ∈ Finset.univ.erase (Fin.last n), g i := by
    apply Finset.prod_congr rfl
    intro i hi
    have H := (Finset.mem_erase.mp hi).1
    have ne : i.val≠n := fun h => H (Fin.ext h)
    simp [f,g,ne]
  rw [H]
  cases q : orderBasisFlag M s (Fin.last n)
  · simp [f,g,q,poly_quotientFactor,insertQuotientRoot,sub_eq_add_neg]
    ring
  · simp [f,g,q,poly_quotientFactor]

set_option maxHeartbeats 1000000 in
theorem free_corrected_minus_unfiltered {m : ℕ} (M : Matroid (Fin (m+1))) (s : FinOrder (m+1))
    (b : Fin (m+1)) (hb : orderBasisFlag M s b = true)
    (H : ∀ k, prefixRankNat M s k < M.eRank.toNat ↔ k ≤ b.val)
    (z : Fin (m+2) → ℝ) :
    let a (i : Fin (m+1)) := z i.castSucc
    freeCorrectedQuotient M s b z - unfilteredQuotientNumerator M s a =
      (C (a (s (Fin.last m))-a (s b)) * filteredQuotientNumerator M s a)*X := by
  dsimp only
  let a (i : Fin (m+1)) := z i.castSucc
  let P := filteredQuotientNumerator M s a
  change freeCorrectedQuotient M s b z - unfilteredQuotientNumerator M s a =
    (C (a (s (Fin.last m))-a (s b)) * P)*X
  have E : freeCorrectedQuotient M s b z =
      if b.val < m then insertQuotientRoot (a (s b)) P else P := rfl
  have F := unfilteredQuotientNumerator_insert_last M s a
  change unfilteredQuotientNumerator M s a =
      if orderBasisFlag M s (Fin.last m) = true then P else insertQuotientRoot (a (s (Fin.last m))) P at F
  rw [E,F]
  by_cases q : b.val < m
  · have hf : orderBasisFlag M s (Fin.last m) ≠ true := by
      intro h
      have hh := (flag_prefix_strict M s (Fin.last m)).mp h
      have hh' := (H _).mp (hh.trans_le (prefixRankNat_le M s (m+1)))
      change m ≤ b.val at hh'
      omega
    rw [ite_eq_left q,ite_eq_right hf]
    unfold insertQuotientRoot
    rw [map_sub]
    ring
  · have hb' : b=Fin.last m := Fin.ext (by change b.val=m; have := b.isLt; omega)
    rw [ite_eq_right q,←hb',ite_eq_left hb,sub_self,sub_self,map_zero,zero_mul,zero_mul]

#print axioms free_corrected_minus_unfiltered
end KiwiLean.Speyer.Structure.Cells
