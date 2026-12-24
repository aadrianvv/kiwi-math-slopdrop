import KiwiLean.R552.VacancyTally

/-!
# An exact deficit bound and saturation for dense rectangles

The unnormalized deficit counts nonedges between vacant opposite
vertices. We derive saturation from the same switching estimate: as
long as at least one left vertex is free, either extension is immediate
or enough marked switches survive to force a larger matching.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Profile.Near

variable {A B : Type*} [Fintype A] [Fintype B] {G : SimpleGraph (A ⊕ B)}
    {r : ℕ} (h : Near G r) (t : ℕ)

def deficit (G : SimpleGraph (A ⊕ B)) (t : ℕ) :=
  (Fintype.card A-t) * (Fintype.card B-t) * matchingCount G t -
    (t+1) * matchingCount G (t+1)

include h

private lemma deficit_count [DecidableEq A] [DecidableEq B] [DecidableRel G.Adj] :
    (t+1) * matchingCount G (t+1) +
      (∑ y : B, ∑ x : A with ¬ G.Adj (.inl x) (.inr y), Nat.card (PairVacant G t x y)) =
    (Fintype.card A-t) * (Fintype.card B-t) * matchingCount G t := by
  rw [← h.marked_total t,← h.pair_total t,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [← sum_filter]
  exact sum_filter_add_sum_filter_not _ _ _

theorem step : (t+1) * matchingCount G (t+1) + deficit G t =
    (Fintype.card A-t) * (Fintype.card B-t) * matchingCount G t := by
  classical
  rw [deficit]
  have := h.deficit_count t
  omega

theorem deficit_bound :
    (t-r) * deficit G t ≤ r * ((Fintype.card A-t) * (Fintype.card B-t) * matchingCount G t) := by
  classical
  rw [deficit,← h.deficit_count t,Nat.add_sub_cancel_left,mul_sum]
  trans ∑ y : B, r * ((Fintype.card A-t) * Nat.card (RightVacant G t y))
  · apply sum_le_sum
    intro y _
    have hl := h.right y
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hl
    rw [mul_sum]
    refine le_trans (sum_le_card_nsmul _ _ _ (fun x _ => h.switch_bound x y t)) ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hl
  · rw [← mul_sum,← mul_sum,h.right_total t,h.deficit_count t,mul_assoc (Fintype.card A-t)]

private lemma extend (ha : t < Fintype.card A) (hb : t+r < Fintype.card B)
    (ht : 0 < matchingCount G t) : 0 < matchingCount G (t+1) := by
  classical
  obtain ⟨⟨M⟩,_⟩ := Nat.card_pos_iff.mp ht
  have hL := h.card_left M.2.1
  have hR := h.card_right M.2.1
  rw [M.2.2] at hL hR
  obtain ⟨⟨⟨x,hx⟩⟩,_⟩ := Nat.card_pos_iff.mp (show 0 <
    Nat.card {x : A // Sum.inl x ∈ free M.1} by omega)
  have he : ∃ y : B, Sum.inr y ∈ free M.1 ∧ G.Adj (.inl x) (.inr y) := by
    by_contra! hn
    let f (z : {y : B // Sum.inr y ∈ free M.1}) : {y : B // ¬ G.Adj (.inl x) (.inr y)} :=
      ⟨z.val,hn z.val z.property⟩
    have hu := le_trans (Nat.card_le_card_of_injective f
      (fun _ _ he => Subtype.ext (congrArg (fun z : {y : B // ¬ G.Adj (.inl x) (.inr y)} => z.val) he))) (h.left x)
    omega
  obtain ⟨y,hy,hadj⟩ := he
  have hi : Insertable G M.1 (bipEdge A B (x,y)) := insertable_mk.mpr ⟨hadj,hx,hy⟩
  apply Nat.card_pos_iff.mpr
  refine ⟨⟨⟨_,hi.isMatching M.2.1,?_⟩⟩,inferInstance⟩
  rw [card_insert_of_notMem hi.notMem,M.2.2]

theorem saturated (hd : 3*r < Fintype.card A) (hab : Fintype.card A ≤ Fintype.card B)
    (ht : t ≤ Fintype.card A) : 0 < matchingCount G t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hm := ih (by omega)
    by_cases hsmall : t+r < Fintype.card B
    · exact h.extend t ht hsmall hm
    have hp : 0 < (Fintype.card A-t) * (Fintype.card B-t) * matchingCount G t :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hm
    by_contra! he
    have hs := h.step t
    rw [Nat.eq_zero_of_le_zero he,mul_zero,zero_add] at hs
    have hb := h.deficit_bound t
    rw [hs] at hb
    exact (Nat.not_lt_of_ge hb) (Nat.mul_lt_mul_of_pos_right (by omega) hp)

#print axioms deficit_bound
#print axioms saturated
end KiwiLean.R552.Profile.Near
