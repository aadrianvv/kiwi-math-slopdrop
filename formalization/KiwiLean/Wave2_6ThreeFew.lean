module

public import KiwiLean.Wave2_6Parity

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Vertex bounds when five nonvertices represent at most three parities. -/

@[expose] public section
namespace KiwiLean.Wave2_6

open Finset

private theorem triple_outside_is_sum {d : ℕ} {X : Finset (LatticePoint d)}
    (hsmall : (X.image paritySignature).card ≤ 3) {r : ParitySignature d}
    (hr : r ∈ tripleSignatures X) (hrX : r ∉ X.image paritySignature) :
    (X.image paritySignature).card = 3 ∧ r = ∑ s ∈ X.image paritySignature, s := by
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hr
  obtain ⟨hYX,hYcard⟩ := mem_powersetCard.mp hY
  obtain ⟨a,b,c,hab,hac,hbc,hYeq⟩ := card_eq_three.mp hYcard
  have haX : paritySignature a ∈ X.image paritySignature :=
    mem_image_of_mem _ (hYX (by simp [hYeq]))
  have hbX : paritySignature b ∈ X.image paritySignature :=
    mem_image_of_mem _ (hYX (by simp [hYeq]))
  have hcX : paritySignature c ∈ X.image paritySignature :=
    mem_image_of_mem _ (hYX (by simp [hYeq]))
  have hsum : (∑ x ∈ Y, paritySignature x) =
      paritySignature a + paritySignature b + paritySignature c := by
    rw [hYeq, sum_insert (by simp [hab,hac]), sum_insert (by simpa using hbc),
      sum_singleton, add_assoc]
  have habP : paritySignature a ≠ paritySignature b := by
    intro h
    exact hrX (by simpa only [hsum,h,paritySignature_add_self,zero_add] using hcX)
  have hacP : paritySignature a ≠ paritySignature c := by
    intro h
    have he : (∑ x ∈ Y, paritySignature x) = paritySignature b := by
      rw [hsum,h,add_right_comm,paritySignature_add_self,zero_add]
    exact hrX (he.symm ▸ hbX)
  have hbcP : paritySignature b ≠ paritySignature c := by
    intro h
    exact hrX (by simpa only [hsum,h,add_assoc,paritySignature_add_self,add_zero] using haX)
  have hIm : (Y.image paritySignature).card = 3 := by
    rw [hYeq, image_insert, image_insert, image_singleton]
    exact card_eq_three.mpr ⟨_,_,_,habP,hacP,hbcP,rfl⟩
  have hsub : Y.image paritySignature ⊆ X.image paritySignature := image_subset_image hYX
  have hPcard : (X.image paritySignature).card = 3 := by
    have hle := card_le_card hsub
    omega
  have heq : Y.image paritySignature = X.image paritySignature :=
    eq_of_subset_of_card_le hsub (by omega)
  have hinj := card_image_iff.mp (hIm.trans hYcard.symm)
  refine ⟨hPcard,?_⟩
  rw [← heq]
  exact (sum_image (f := id) hinj).symm

private theorem union_midpointClosed {d : ℕ} {V X : Finset (LatticePoint d)}
    (hmid : MidpointClosed V X) : MidpointClosed (V ∪ X) X := by
  intro a b ha hb hn hp
  simp only [mem_union,or_assoc,or_self] at ha hb
  exact hmid ha hb hn hp

private theorem class_succ_le_union {d : ℕ} {V X : Finset (LatticePoint d)}
    (hdis : Disjoint V X) {r : ParitySignature d} (hr : r ∈ X.image paritySignature) :
    (parityClass V r).card + 1 ≤ (parityClass (V ∪ X) r).card := by
  obtain ⟨x,hx,hrx⟩ := mem_image.mp hr
  have hxnot : x ∉ parityClass V r := fun hh => disjoint_left.mp hdis (mem_filter.mp hh).1 hx
  have hsub : insert x (parityClass V r) ⊆ parityClass (V ∪ X) r := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_filter.mpr ⟨mem_union_right _ hx, hrx⟩
    · obtain ⟨hyV,hyP⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_union_left _ hyV,hyP⟩
  simpa only [card_insert_of_notMem hxnot] using card_le_card hsub

private theorem class_le_two_of_three_nonvertex_parities {d : ℕ}
    {V X : Finset (LatticePoint d)} (hX : X.card = 5) (hmid : MidpointClosed V X)
    (hdis : Disjoint V X) (hthree : (X.image paritySignature).card = 3)
    {r : ParitySignature d} (hr : r ∈ X.image paritySignature) : (parityClass V r).card ≤ 2 := by
  by_contra! h
  have hmid' := union_midpointClosed hmid
  have h4 := class_card_le_four (V ∪ X) X hX hmid' r
  have hs := class_succ_le_union hdis hr
  have hc : (parityClass (V ∪ X) r).card = 4 := by omega
  exact class_four_not_in_three_nonvertex_parities hX hmid' hc hthree hr

/-- With exactly three nonvertex parities only one class can exceed size two.
With at most two nonvertex parities at most two classes can exceed size two,
and those classes have size at most three. -/
theorem vertex_card_le_pow_add_two_of_le_three_parities {d : ℕ}
    {V X : Finset (LatticePoint d)} (hX : X.card = 5) (hmid : MidpointClosed V X)
    (hdis : Disjoint V X) (hfew : (X.image paritySignature).card ≤ 3) :
    V.card ≤ 2^(d+1) + 2 := by
  let P := X.image paritySignature
  by_cases hthree : P.card = 3
  · let r₀ := ∑ s ∈ P, s
    have hclass (r : ParitySignature d) :
        (parityClass V r).card ≤ 2 + (if r = r₀ then 2 else 0) := by
      by_cases hr : r = r₀
      · rw [ite_eq_left hr]
        exact class_card_le_four V X hX hmid r
      · rw [ite_eq_right hr, add_zero]
        by_contra! hc
        by_cases hrP : r ∈ P
        · exact hc.not_ge (class_le_two_of_three_nonvertex_parities hX hmid hdis hthree hrP)
        · exact hr (triple_outside_is_sum hfew (class_mem_tripleSignatures hmid hc) hrP).2
    have hsum := sum_le_sum (s := (univ : Finset (ParitySignature d))) (fun r _ => hclass r)
    rw [← vertex_card_eq_sum_classes, sum_add_distrib] at hsum
    simpa [Fintype.card_fun,ZMod.card,pow_succ] using hsum
  · have hP2 : P.card ≤ 2 := by
      change P.card ≤ 3 at hfew
      omega
    have hpr {r : ParitySignature d} (hr : 2 < (parityClass V r).card) : r ∈ P := by
      by_contra h
      have H := (triple_outside_is_sum hfew (class_mem_tripleSignatures hmid hr) h).1
      exact hthree H
    have hsum := vertex_card_le_by_charges V P ∅ (fun r => by
      simp only [notMem_empty,ite_false,add_zero]
      by_cases hr : 2 < (parityClass V r).card
      · rw [ite_eq_left (hpr hr)]
        have h4 := class_card_le_four (V ∪ X) X hX (union_midpointClosed hmid) r
        have hs := class_succ_le_union hdis (hpr hr)
        omega
      · have h := le_of_not_gt hr
        omega)
    simpa using (hsum.trans (Nat.add_le_add_left hP2 _))

/-- Dimension three needs at most eighteen vertices in these cases. -/
theorem vertex_card_le_eighteen_of_le_three_parities
    {V X : Finset (LatticePoint 3)} (hX : X.card = 5) (hmid : MidpointClosed V X)
    (hdis : Disjoint V X) (hfew : (X.image paritySignature).card ≤ 3) : V.card ≤ 18 :=
  vertex_card_le_pow_add_two_of_le_three_parities hX hmid hdis hfew

#print axioms vertex_card_le_pow_add_two_of_le_three_parities
#print axioms vertex_card_le_eighteen_of_le_three_parities

end KiwiLean.Wave2_6
