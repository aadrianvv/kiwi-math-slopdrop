module

public import KiwiLean.SpeyerP2bcSupport.QuotientCollision
public import KiwiLean.SpeyerP2bcSupport.FreeSlotGrouped

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Polynomial
open scoped BigOperators Classical Polynomial

theorem bool_eq_of_eq_true_iff (a b : Bool) (h : a=true ↔ b=true) : a=b := by
  cases a <;> cases b <;> simp_all

noncomputable def freeSlotFact {m : ℕ} (M : Matroid (Fin (m+1))) (s : FinOrder (m+1))
    (z : Fin (m+2) → ℝ) (i : Fin (m+1)) : ℝ[X] :=
  poly_quotientFactor (z (s i).castSucc) (orderBasisFlag M s i) (decide (i.val=m))

theorem insertion_free_order_numerator {m : ℕ} (M : Matroid (Fin (m+1))) (hM : M.E=Set.univ)
    (s : FinOrder (m+1)) (p : Fin (m+2)) (b : Fin (m+1))
    (hb : orderBasisFlag M s b = true)
    (H : ∀ k, prefixRankNat M s k < M.eRank.toNat ↔ k ≤ b.val)
    (z : Fin (m+2) → ℝ) :
    let w := z (Fin.last (m+1))
    let P := ∏ i, freeSlotFact M s z i
    let B := z (s b).castSucc
    let L := z (s (Fin.last m)).castSucc
    (∏ j, poly_quotientFactor (z (insertFreeOrder s p j)) (orderBasisFlag (addFreePoint M) (insertFreeOrder s p) j)
        (decide (j.val=m+1))) =
      if p.val < b.val+1 then C B*(if b.val < m then insertQuotientRoot B P else P) else
        if p.val < m+1 then C w*insertQuotientRoot w P else
          C w*(if b.val < m then insertQuotientRoot L P else P) := by
  dsimp only
  let t := insertFreeOrder s p
  let w := z (Fin.last (m+1))
  let P := ∏ i, freeSlotFact M s z i
  let B := z (s b).castSucc
  let L := z (s (Fin.last m)).castSucc
  let f (i : Fin (m+1)) := freeSlotFact M s z i
  let g (i : Fin (m+1)) :=
    poly_quotientFactor (z (s i).castSucc)
      (orderBasisFlag (addFreePoint M) t (p.succAbove i))
      (decide ((p.succAbove i).val=m+1))
  have J (i : Fin (m+1)) :
      orderBasisFlag (addFreePoint M) t (p.succAbove i) =
        (orderBasisFlag M s i && decide (¬(i=b ∧ p.val≤b.val))) := by
    apply bool_eq_of_eq_true_iff
    rw [addFreePoint_old_flag_pivot_characterization M hM s p b H]
    by_cases ht : i=b <;> simp [ht]
  have K : orderBasisFlag (addFreePoint M) t p = decide (p.val≤b.val) := by
    apply bool_eq_of_eq_true_iff
    rw [addFreePoint_flag_new M hM,H]
    simp
  have E :
      (∏ j, poly_quotientFactor (z (t j)) (orderBasisFlag (addFreePoint M) t j) (decide (j.val=m+1))) =
        poly_quotientFactor w (decide (p.val≤b.val)) (decide (p.val=m+1)) * ∏ i, g i := by
    rw [Fin.prod_univ_succAbove _ p,insertFreeOrder_at,K]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [insertFreeOrder_skip]
  rw [E]
  by_cases hp : p.val < m+1
  · have hp' : p ≠ Fin.last (m+1) := fun h => (Nat.ne_of_lt hp) (congrArg Fin.val h)
    have D (i : Fin (m+1)) : decide ((p.succAbove i).val=m+1) = decide (i.val=m) := by
      apply Bool.decide_congr
      simpa only [Fin.ext_iff,Fin.val_last] using (Fin.succAbove_eq_last_iff (b:=i) hp')
    by_cases hpb : p.val≤b.val
    · have hpz : p.val<b.val+1 := by omega
      rw [ite_eq_left hpz]
      have hB : f b = 1 := by simp [f,freeSlotFact,poly_quotientFactor,hb]
      have equal (i : Fin (m+1)) (hi : i≠b) : g i = f i := by simp [g,f,freeSlotFact,J,D,hi]
      have G : (∏ i, g i) = g b * P := by
        rw [←Finset.mul_prod_erase Finset.univ g (Finset.mem_univ b)]
        have hprod : (∏ i ∈ Finset.univ.erase b,g i) = ∏ i ∈ Finset.univ.erase b,f i :=
          Finset.prod_congr rfl fun i hi => equal i (Finset.mem_erase.mp hi).1
        rw [hprod]
        change g b * _ = g b * ∏ i, f i
        rw [←Finset.mul_prod_erase Finset.univ f (Finset.mem_univ b),hB,one_mul]
      rw [G]
      by_cases hbl : b.val < m
      · have hbne : b.val≠m := Nat.ne_of_lt hbl
        simp [hpb,g,J,D,hbl,hbne,poly_quotientFactor,insertQuotientRoot,P,mul_assoc,sub_eq_add_neg]
      · have hbe : b.val=m := by have := b.isLt; omega
        have hpm : p.val ≤ m := by omega
        simp [hpm,g,J,D,hbe,poly_quotientFactor,P]
    · have notp : ¬ p.val<b.val+1 := by omega
      rw [ite_eq_right notp,ite_eq_left hp]
      have eqg (i : Fin (m+1)) : g i=f i := by simp [g,f,freeSlotFact,J,D,hpb]
      have G : (∏ i, g i) = P := Finset.prod_congr rfl fun i _ => eqg i
      rw [G]
      simp [hpb,Nat.ne_of_lt hp,poly_quotientFactor,insertQuotientRoot,w,P,mul_assoc,sub_eq_add_neg]
  · have hpe : p = Fin.last (m+1) := Fin.ext (by change p.val=m+1; have := p.isLt; omega)
    subst p
    have Hlt : ¬ (Fin.last (m+1)).val < b.val+1 := by change ¬ m+1 < b.val+1; have := b.isLt; omega
    rw [ite_eq_right Hlt,ite_eq_right (by simp)]
    have hb_le : b.val ≤ m := by have := b.isLt; omega
    have hbnd : ¬ m < b.val := not_lt_of_ge hb_le
    have D (i : Fin (m+1)) : decide (((Fin.last (m+1)).succAbove i).val=m+1) = false := by
      simp only [Fin.succAbove_last_apply,Fin.val_castSucc]
      exact Bool.decide_false (Nat.ne_of_lt i.isLt)
    let e := Fin.last m
    have eqg (i : Fin (m+1)) (hi : i ≠ e) : g i = f i := by
      have ht : i.val≠m := fun h => hi (Fin.ext h)
      dsimp only [g,f,freeSlotFact]
      rw [J,D]
      simp [hb_le,ht]
    have G : (∏ i, g i) =
        if b.val < m then (1-C L*X)*P else P := by
      rw [←Finset.mul_prod_erase Finset.univ g (Finset.mem_univ e)]
      have hprod : (∏ i ∈ Finset.univ.erase e,g i) = ∏ i ∈ Finset.univ.erase e,f i :=
        Finset.prod_congr rfl fun i hi => eqg i (Finset.mem_erase.mp hi).1
      rw [hprod]
      have EP : P = f e * ∏ i ∈ Finset.univ.erase e,f i :=
        (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ e)).symm
      rw [EP]
      by_cases hbl : b.val < m
      · have hf : orderBasisFlag M s e = false := by
          by_contra ht
          have hp : orderBasisFlag M s e = true := Bool.eq_true_of_not_eq_false ht
          have Hlt := (flag_prefix_strict M s e).mp hp
          have hlead := (H e.val).mp (Hlt.trans_le (prefixRankNat_le M s (e.val+1)))
          change m ≤ b.val at hlead
          omega
        dsimp only [g,f,freeSlotFact]
        rw [J,D]
        simp [hb_le,poly_quotientFactor,hf,e,hbl,L]
        ring
      · have hbe : b=e := Fin.ext (by change b.val=m; have := b.isLt; omega)
        have H' : orderBasisFlag M s e = true := hbe ▸ hb
        dsimp only [g,f,freeSlotFact]
        rw [J,D]
        simp [hbnd,poly_quotientFactor,H',hbl]
    rw [G]
    by_cases hbl : b.val < m <;> simp [hbl,hbnd,poly_quotientFactor,insertQuotientRoot,w,L,P]

#print axioms insertion_free_order_numerator
end KiwiLean.Speyer.Structure.Cells
