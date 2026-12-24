import KiwiLean.S0047.TwoRowShapeGeometry
import KiwiLean.S0047.ExteriorUniversality

/-! A rectangle can be assembled from strips of 2 and 3 rows. Each strip can
contribute either 0 or the maximal possible second row. The initial staircase
fills all gaps. This avoids invoking arbitrary strictly-decreasing-shape cyclic
surjections or an unformalized Young-rule assertion for the residual shape. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl

private lemma one_row_height (n : ℕ) (hn : 0<n) : (twoRow n 0).colLen 0=1 := by
  apply col_via_rows; intro k; rw [twoRow_row]; split_ifs <;> omega

private lemma zero_rect (h : ℕ) (hh : 1≤h) : SomeSign (rect h 4) (twoRow (4*h) 0) := by
  let a := canonicalTableau _ (show (rect h 4).card=4*h by rw [rect_card,Nat.mul_comm])
  let t := canonicalTableau _ (twoRow_card (n:=4*h) (j:=0) (by omega))
  apply SomeSign.of_ordinary a t
  rw [trivial_square_multiplicity a t (one_row_height _ (by omega))]
  decide

private lemma choose_block (R k b : ℕ) (hR : 10≤R) (hb : b≤3) (hk : 2*k≤R+4*b) :
    ∃ q, (q=0 ∨ q=2*b) ∧ q≤k ∧ 2*(k-q)≤R ∧ 2*q≤4*b := by
  by_cases H : 2*k≤R
  · exact ⟨0,Or.inl rfl,by omega,by omega,by omega⟩
  · exact ⟨2*b,Or.inr rfl,by omega,by omega,by omega⟩

/-- Only the two indicated fixed small rectangular ranks enter the proof. -/
theorem rectangle_split (z₂ : SomeSign (rect 2 4) (twoRow 8 4))
    (z₃ : SomeSign (rect 3 4) (twoRow 12 6)) (h R k : ℕ) (hR : 10≤R)
    (hh : 2≤h) (hk : 2*k≤R+4*h) :
    ∃ i j, i+j=k ∧ 2*i≤R ∧ 2*j≤4*h ∧ SomeSign (rect h 4) (twoRow (4*h) j) := by
  induction h using Nat.strong_induction_on generalizing k with
  | h h ih =>
    by_cases hsmall : h≤3
    · obtain ⟨q,hq,hl,hr,ht⟩ := choose_block R k h hR hsmall hk
      refine ⟨k-q,q,by omega,hr,ht,?_⟩
      rcases hq with rfl|rfl
      · exact zero_rect h (by omega)
      · rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
        · exact z₂
        · exact z₃
    · let b := h-2
      have hb : b+2=h := by dsimp [b]; omega
      obtain ⟨q,hq,hl,hr,ht⟩ := choose_block (R+4*b) k 2 (by omega) (by decide) (by omega)
      obtain ⟨i,j,hij,hi,hj,hP⟩ := ih b (by omega) (k-q) (by omega) hr
      have hB : SomeSign (rect 2 4) (twoRow 8 q) := by
        rcases hq with rfl|rfl
        · exact zero_rect 2 (by decide)
        · exact z₂
      refine ⟨i,j+q,by omega,hi,by omega,?_⟩
      have E := hP.vertical hB
      rw [rect_vAdd,twoRow_hAdd hj ht,hb,show 4*b+8=4*h by omega] at E
      exact E

theorem residual_some_sign (z₂ : SomeSign (rect 2 4) (twoRow 8 4))
    (z₃ : SomeSign (rect 3 4) (twoRow 12 6)) (h k : ℕ) (hh : 4≤h)
    (hk : 2*k≤(residual h).card) : SomeSign (residual h) (twoRow (residual h).card k) := by
  have hn : 10 ≤ (staircase h).card := by
    have H := staircase_card_double h
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hh
    rw [ht] at H ⊢
    nlinarith
  rw [residual_card] at hk ⊢
  obtain ⟨i,j,hij,hi,hj,H⟩ := rectangle_split z₂ z₃ h _ k hn (by omega) hk
  let hA : SomeSign (staircase h) (twoRow (staircase h).card i) := ⟨true,positive_twoRow h (by omega) i hi⟩
  have M := hA.horizontal H
  rwa [twoRow_hAdd hi hj,hij] at M

#print axioms rectangle_split
#print axioms residual_some_sign
end
end KiwiLean.S0047.Shape
