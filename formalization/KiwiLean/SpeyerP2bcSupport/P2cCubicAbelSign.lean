module

public import KiwiLean.SpeyerP2bcSupport.P2cCutSign
public import KiwiLean.SpeyerP2bcSupport.P2cCubicRayNonneg
public import KiwiLean.SpeyerP2bcSupport.P2cActualCubicChart

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators Polynomial

theorem filteredRoots_coeff_one_eq_trace {I : Type*} [Fintype I] [DecidableEq I]
    (b : I→Bool) (z : I→ℝ) (q : I) :
    (filteredRoots b z q).coeff 1 = quotientTrace b z q := by
  let T : Finset I := Finset.univ.filter (fun i => b i=false ∧ i≠q)
  have E : filteredRoots b z q = ∏ i∈T,(1+C (z i)*X) := by
    unfold filteredRoots T
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    cases b i <;> by_cases he : i=q <;> simp [he]
  rw [E,prod_one_CX_coeff_one,quotientTrace]
  unfold T
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases b i <;> by_cases he : i=q <;> simp [he]

theorem quotientTrace_last_for_order {n : ℕ} (D : Matroid (Fin (n+2))) (hg : D.E=univ)
    (hc : ∀ i,¬D.IsColoop i) (s : FinOrder (n+2)) (z : Fin (n+2)→ℝ) :
    quotientTrace (orderBasisFlag D s) (z ∘ s) (Fin.last (n+1)) =
      (∑ j, z j) - (∑ i∈orderA D s,z (s i)) - z (s (Fin.last (n+1))) := by
  rw [quotientTrace_eq,orderBasisFlag_last D s hg hc]
  simp only [Bool.false_eq_true,ite_false,Function.comp_apply]
  congr 1
  unfold quotientTotal
  rw [←Equiv.sum_comp s z,orderA,Finset.sum_filter,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases orderBasisFlag D s i <;> simp

theorem cubic_abel_shift {n : ℕ} (D : Matroid (Fin (n+2))) (hg : D.E=univ)
    (hc : ∀ i,¬D.IsColoop i) (I : Set (Fin (n+2))) (hI : D.IsBase I)
    (a : Fin (n+2)) (z : Fin (n+2)→ℝ) (s : FinOrder (n+2)) :
    quotientTrace (orderBasisFlag D s) (z ∘ s) (Fin.last (n+1)) +
      ((∑ j, if j∈I then z j else 0)+z a-(∑ j,z j)) =
      ∑ i : Fin (n+1),
        ((zRank D (orderPrefixSet s (i.val+1))-zCard (I∩orderPrefixSet s (i.val+1)) -
          (if a∈orderPrefixSet s (i.val+1) then 1 else 0) : ℤ):ℝ) *
          (z (s i.succ)-z (s i.castSucc)) := by
  rw [quotientTrace_last_for_order D hg hc s z]
  have H (s' : FinOrder (n+2)) : (∑ j∈cutPositions s' I,z (s' j))=∑ j, if j∈I then z j else 0 := by
    simp only [cutPositions,Finset.sum_filter]
    exact Equiv.sum_comp s' (fun j => if j∈I then z j else 0)
  rw [← H s]
  have P := cutPositions_base_prefix_difference D hg s I hI z
  have K := sum_tail_gaps (z ∘ s) (s.symm a)
  simp only [Function.comp_apply,s.apply_symm_apply] at K
  calc
    _ = ((∑ j∈cutPositions s I,z (s j))-(∑ i∈orderA D s,z (s i))) -
          (z (s (Fin.last (n+1))) - z a) := by ring
    _ = _ := by
      rw [P,K,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have H : (s.symm a).val ≤ i.val ↔ a∈orderPrefixSet s (i.val+1) := by
        change (s.symm a).val ≤ i.val ↔ (s.symm a).val < i.val+1
        omega
      simp only [H,Int.cast_sub]
      by_cases h : a∈orderPrefixSet s (i.val+1)
      · simp [h]
        ring
      · simp [h]

theorem cubic_mixed_chamber_nonnegative {n : ℕ} (D K : Matroid (Fin (n+2)))
    (hgD : D.E=univ) (hgK : K.E=univ) (hcD : ∀ i,¬D.IsColoop i)
    (hnK : ∀ i,K.IsNonloop i) (hr : 2≤K.eRank.toNat)
    (I : Set (Fin (n+2))) (hI : D.IsBase I) (a : Fin (n+2))
    (hF : ∀ F, K.IsFlat F → F ≠ univ →
      0 ≤ zRank D F-zCard (I∩F)-(if a∈F then 1 else 0))
    (z : Fin (n+2)→ℝ) (hz : Function.Injective z) :
    0 ≤ ∑ s : FixedOrder (n+2),
      quotientProduct (orderBasisFlag K s) (z ∘ s) *
        (basisFactor (orderBasisFlag D s) (z ∘ s)).coeff (K.eRank.toNat-2) *
        (filteredRoots (orderBasisFlag D s) (z ∘ s) (Fin.last (n+1))).coeff 1 /
          adjacentDenom (List.ofFn (z ∘ s)) := by
  let j := K.eRank.toNat-2
  let W (s : FinOrder (n+2)) :=
    quotientProduct (orderBasisFlag K s) (z ∘ s)*(basisFactor (orderBasisFlag D s) (z ∘ s)).coeff j
  let H (F : Set (Fin (n+2))) : ℝ := ((zRank D F-zCard (I∩F)-(if a∈F then 1 else 0):ℤ):ℝ)
  let c : ℝ := (∑ i, if i∈I then z i else 0)+z a-(∑ i,z i)
  have zero := mixed_flag_zero_below_rank D K hgD hgK j (by dsimp [j]; omega) z hz
  have z0 : (∑ s, W s/orderD z s) = 0 := by
    simpa only [W,adjacentDenom_ofFn,Function.comp_apply,orderD] using zero
  simp only [filteredRoots_coeff_one_eq_trace,adjacentDenom_ofFn,Function.comp_apply]
  change 0 ≤ ∑ s, W s*(quotientTrace (orderBasisFlag D s) (z ∘ s) (Fin.last (n+1))) / orderD z s
  have E : (∑ s, W s*(quotientTrace (orderBasisFlag D s) (z ∘ s) (Fin.last (n+1))) / orderD z s) =
      ∑ s, (W s / orderD z s) *
        (quotientTrace (orderBasisFlag D s) (z ∘ s) (Fin.last (n+1))+c) := by
    simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,z0,zero_mul,add_zero]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [E]
  have eq : (∑ s, W s/orderD z s *
      (quotientTrace (orderBasisFlag D s) (z ∘ s) (Fin.last (n+1))+c)) =
      ∑ s, ∑ i : Fin (n+1), W s/deletedEdgeDen z s i * H (orderPrefixSet s (i.val+1)) := by
    apply Finset.sum_congr rfl
    intro s _
    rw [cubic_abel_shift D hgD hcD I hI a z s,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hd : z (s i.succ)-z (s i.castSucc) ≠ 0 :=
      sub_ne_zero.mpr (fun he => Fin.castSucc_lt_succ.ne ((s.injective (hz he)).symm))
    rw [orderD_eq_edge_times_deleted z s i]
    change _ * (H _ * _) = _
    rw [mul_comm (H _) _,←mul_assoc,div_mul_eq_div_div_swap,div_mul_cancel₀ _ hd]
  rw [eq,regroup_generic_deleted_edge_weights W H z]
  apply Finset.sum_nonneg
  intro F _
  split_ifs with h
  · have S := cutMixedWeight_sign D K hgD hgK hnK hr F h.1 h.2 z hz
    change 0 ≤ cutMixedWeight D K F z j * H F
    by_cases hflat : K.IsFlat F
    · exact mul_nonneg S.1 (by unfold H; exact_mod_cast hF F hflat h.2)
    · rw [S.2 hflat,zero_mul]
  · exact le_rfl

#print axioms cubic_mixed_chamber_nonnegative
end KiwiLean.Speyer.Structure.Cells
