module

public import KiwiLean.SpeyerP2bcSupport.P2bQuotientDegreeAll
public import KiwiLean.SpeyerP2bcSupport.P2bBlockBridge
public import KiwiLean.SpeyerP2bcSupport.GenericCutRegroup

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Polynomial Set
open scoped BigOperators Classical Polynomial

noncomputable def filteredQuotientNumerator {n : ℕ} (M : Matroid (Fin (n+1)))
    (s : FinOrder (n+1)) (z : Fin (n+1) → ℝ) : ℝ[X] :=
  ∏ j, poly_quotientFactor (z (s j)) (orderBasisFlag M s j) (decide (j.val=n))

theorem cut_filtered_coeff_zero_spanning {n : ℕ} (M : Matroid (Fin (n+2))) (hG : M.E=univ)
    (F : Set (Fin (n+2))) (hne : F.Nonempty) (hp : F ≠ univ) (hspan : M.eRk F=M.eRank)
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) (d : ℕ) (hd : d+1<M.eRank.toNat) :
    (∑ s, if refinesPoint s (centeredCutPoint F) then (filteredQuotientNumerator M s z).coeff d /
      tiedDen s (centeredCutPoint F) z else 0) = 0 := by
  obtain ⟨s,hs⟩ := exists_order_refines_centeredCut F
  let x := centeredCutPoint F
  let a := levelAt s x 0
  let b := levelAt s x (Fin.last (n+1))
  let N := canonicalBlock M s x hs a
  let T := canonicalBlock M s x hs b
  let za := localBlockLabels s s x hs z a
  let zb := localBlockLabels s s x hs z b
  have E := quotient_flag_coeff_factorization_at M hG s x hs z d
  change (∑ s, if refinesPoint s x then (filteredQuotientNumerator M s z).coeff d / tiedDen s x z else 0) = _ at E
  rw [E,prod_levels_centeredCut F hne hp s hs,blockQuotientPoly_eq_local,blockQuotientPoly_eq_local]
  have hab : a≠b := (levels_centeredCut_two F hne hp s hs).1
  change (localQuotientPoly N za (decide (a=b)) * localQuotientPoly T zb (decide (b=b))).coeff d = 0
  rw [Bool.decide_false hab, decide_eq_true rfl]
  have HN : N.eRank.toNat=M.eRank.toNat := by
    change ((blockMatroid M x a.val).comap (blockEnumeration s s x hs a)).eRank.toNat = _
    rw [chart_rank _ _ (blockEnumeration_range M s s x hs hs a)]
    change (blockMatroid M x (x.val (s 0))).eRank.toNat = _
    rw [blockMatroid_first_cut M F hne s hs,eRank_restrict,hspan]
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro j hj
  have Hj := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  have H := localQuotientPoly_coeff_zero_below_top N (canonicalBlock_ground M s x hs a) za
    (hz.comp (blockEnumeration_injective s s x hs a)) false (by simp) j.1 (by omega)
  rw [H,zero_mul]

theorem filtered_spanning_cut_total_zero {n : ℕ} (M : Matroid (Fin (n+2))) (hG : M.E=univ)
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) (d : ℕ) (hd : d+1<M.eRank.toNat) :
    (∑ s, ∑ i : Fin (n+1), ((filteredQuotientNumerator M s z).coeff d / deletedEdgeDen z s i) *
      (if M.eRk (orderPrefixSet s (i.val+1))=M.eRank then (1:ℝ) else 0)) = 0 := by
  rw [regroup_generic_deleted_edge_weights (fun s => (filteredQuotientNumerator M s z).coeff d)
    (fun F => if M.eRk F=M.eRank then (1:ℝ) else 0) z]
  apply Finset.sum_eq_zero
  intro F _
  by_cases h : F.Nonempty ∧ F ≠ univ
  · rw [ite_eq_left h]
    by_cases hS : M.eRk F=M.eRank
    · rw [cut_filtered_coeff_zero_spanning M hG F h.1 h.2 hS z hz d hd,zero_mul]
    · rw [ite_eq_right hS,mul_zero]
  · exact ite_eq_right h

#print axioms filtered_spanning_cut_total_zero
end KiwiLean.Speyer.Structure.Cells
