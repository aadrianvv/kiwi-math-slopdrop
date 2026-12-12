module

public import KiwiLean.SpeyerP2bcSupport.FreeSlotNumerator

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure Matroid Polynomial
open scoped BigOperators Classical Polynomial

noncomputable def freeCorrectedQuotient {m : ℕ} (M : Matroid (Fin (m+1))) (s : FinOrder (m+1))
    (b : Fin (m+1)) (z : Fin (m+2) → ℝ) : ℝ[X] :=
  let P := ∏ i, freeSlotFact M s z i
  if b.val < m then insertQuotientRoot (z (s b).castSucc) P else P

theorem insertion_free_order_sum {m : ℕ} (M : Matroid (Fin (m+1))) (hM : M.E=Set.univ)
    (s : FinOrder (m+1)) (b : Fin (m+1)) (hb : orderBasisFlag M s b = true)
    (H : ∀ k, prefixRankNat M s k < M.eRank.toNat ↔ k ≤ b.val)
    (z : Fin (m+2) → ℝ) (hz : Function.Injective z) :
    (∑ p : Fin (m+2), C ((adjacentDenom (List.ofFn (z ∘ insertFreeOrder s p)))⁻¹) *
      ∏ j, poly_quotientFactor (z (insertFreeOrder s p j)) (orderBasisFlag (addFreePoint M) (insertFreeOrder s p) j)
        (decide (j.val=m+1))) =
      C ((adjacentDenom (List.ofFn (fun j => z (s j).castSucc)))⁻¹) * freeCorrectedQuotient M s b z := by
  let L : List ℝ := List.ofFn (fun j => z (s j).castSucc)
  let w := z (Fin.last (m+1))
  let a (i : ℕ) := L.getD (i-1) 0
  let P := ∏ i, freeSlotFact M s z i
  have Hlen : L.length = m+1 := List.length_ofFn
  have hnz : adjacentDenom L ≠ 0 := denom_ne_zero_of_nodup L
    (List.nodup_ofFn.mpr (hz.comp ((Fin.castSucc_injective _).comp s.injective)))
  have ab : a (b.val+1) = z (s b).castSucc := by
    change L.getD (b.val+1-1) 0 = _
    rw [Nat.add_sub_cancel,getD_shifted L _ (by rw [Hlen]; exact b.isLt)]
    simp only [L,List.getElem_ofFn]
  have al : a (m+1) = z (s (Fin.last m)).castSucc := by
    change L.getD (m+1-1) 0 = _
    rw [Nat.add_sub_cancel,getD_shifted L _ (by rw [Hlen]; omega)]
    simp only [L,List.getElem_ofFn]
    rfl
  have hb' : w ≠ a (b.val+1) := by
    rw [ab]
    exact fun h => (Fin.castSucc_ne_last _).symm (hz h)
  have hl' : w ≠ a (m+1) := by
    rw [al]
    exact fun h => (Fin.castSucc_ne_last _).symm (hz h)
  let Q (i : ℕ) : ℝ[X] :=
    if i < b.val+1 then C (a (b.val+1))*(if b.val+1 < m+1 then insertQuotientRoot (a (b.val+1)) P else P)
    else if i < m+1 then C w * insertQuotientRoot w P
    else C w * (if b.val+1 < m+1 then insertQuotientRoot (a (m+1)) P else P)
  have HQ (p : Fin (m+2)) :
      (∏ j, poly_quotientFactor (z (insertFreeOrder s p j)) (orderBasisFlag (addFreePoint M) (insertFreeOrder s p) j)
        (decide (j.val=m+1))) = Q p.val := by
    rw [insertion_free_order_numerator M hM s p b hb H z]
    simp only [Q,ab,al,Nat.add_lt_add_iff_right,w,P]
  simp_rw [HQ]
  have he (p : Fin (m+2)) :
      (adjacentDenom (List.ofFn (z ∘ insertFreeOrder s p)))⁻¹ =
        (adjacentDenom L)⁻¹ * insertionWeight (m+1) (fun i => 1/(w-a i)) p.val := by
    rw [←insertion_free_order_denominator s p (by omega) z hz]
    field_simp [hnz]
    rfl
  simp_rw [he,map_mul,mul_assoc]
  rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range
    (fun p => C (insertionWeight (m+1) (fun i => 1/(w-a i)) p)*Q p) (m+2)]
  have he' := insertion_polynomial_one_order (n:=m+1) (j:=b.val+1)
    (by omega) (by omega) b.isLt w a hb' hl' P
  change (∑ i ∈ Finset.range (m+2), C (insertionWeight (m+1) (fun i => 1/(w-a i)) i)*Q i) = _ at he'
  rw [he']
  simp only [freeCorrectedQuotient,Nat.add_lt_add_iff_right,ab,P,L]

#print axioms insertion_free_order_sum
end KiwiLean.Speyer.Structure.Cells
