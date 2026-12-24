import KiwiLean.R552.VacancySwitch

/-!
# Counting possible insertions in a rectangular graph

Count ordered pairs of vacant vertices by the two marked vertices
and by the matching. For adjacent pairs the same total is also the
number of larger matchings with one distinguished edge.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Profile.Near

variable {A B : Type*} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} {r : ℕ} (h : Near G r) (t : ℕ)

include h

theorem right_total :
    ∑ y, Nat.card (RightVacant G t y) = (Fintype.card B-t) * matchingCount G t := by
  classical
  have he (M : SizedMatching G t) :
      Nat.card {y : B // Sum.inr y ∈ free M.1} = Fintype.card B-t := by
    have hu := h.card_right M.2.1
    rw [M.2.2] at hu
    omega
  rw [matchingCount_eq_card,mul_comm,← card_univ,← smul_eq_mul,← sum_const]
  simp only [RightVacant,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun M _ => by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter] using he M

lemma pair_fiber (y : B) :
    ∑ x, Nat.card (PairVacant G t x y) = (Fintype.card A-t) * Nat.card (RightVacant G t y) := by
  classical
  simp only [PairVacant,RightVacant,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro M _
  by_cases hv : Sum.inr y ∈ free M.val
  · have hu := h.card_left M.2.1
    rw [M.2.2] at hu
    have he : Nat.card {x : A // Sum.inl x ∈ free M.1} = Fintype.card A-t := by omega
    simpa only [hv,and_true,ite_true,mul_one,Nat.card_eq_fintype_card,
      Fintype.card_subtype,card_filter] using he
  · simp [hv]

theorem pair_total :
    (∑ y, ∑ x, Nat.card (PairVacant G t x y)) =
      (Fintype.card A-t) * (Fintype.card B-t) * matchingCount G t := by
  simp_rw [h.pair_fiber t]
  rw [← mul_sum,h.right_total t,mul_assoc]

private lemma legal_pairs (M : SizedMatching G t) :
    Nat.card {p : A × B // G.Adj (.inl p.1) (.inr p.2) ∧
      Sum.inl p.1 ∈ free M.val ∧ Sum.inr p.2 ∈ free M.val} =
      Nat.card (LegalEdge G M.val) := by
  let f (p : {p : A × B // G.Adj (.inl p.1) (.inr p.2) ∧
      Sum.inl p.1 ∈ free M.val ∧ Sum.inr p.2 ∈ free M.val}) :
      LegalEdge G M.val := ⟨bipEdge A B p.1, insertable_mk.mpr p.property⟩
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨fun _ _ he =>
    Subtype.ext ((bipEdge A B).injective (congrArg Subtype.val he)),?_⟩
  rintro ⟨e,he⟩
  obtain ⟨p,rfl⟩ := exists_bipEdge (SimpleGraph.edgeSet_mono h.sub he.1)
  exact ⟨⟨p,insertable_mk.mp he⟩,rfl⟩

theorem marked_total [DecidableRel G.Adj] :
    (∑ y, ∑ x, if G.Adj (.inl x) (.inr y) then Nat.card (PairVacant G t x y) else 0) =
      (t+1) * matchingCount G (t+1) := by
  classical
  rw [← sum_insertable]
  simp_rw [← h.legal_pairs t]
  simp only [PairVacant,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,
    Fintype.sum_prod_type]
  rw [sum_comm (s := (univ : Finset B))]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext x; rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases ha : G.Adj (.inl x) (.inr y) <;> simp [ha]

#print axioms pair_total
#print axioms marked_total
end KiwiLean.R552.Profile.Near
