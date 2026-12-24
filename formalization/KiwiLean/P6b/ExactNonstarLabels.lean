import Mathlib

/-! Fix the two witnessing inversions in the word *before* labeling its
slots. Their labels determine an ordered disjoint pair of omitted edges;
each remaining label is an endpoint of an omitted edge. -/
namespace KiwiLean.P6b.Exact

open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]

def endpoints (D : Finset (α × α)) : Finset α :=
  D.image Prod.fst ∪ D.image Prod.snd

theorem endpoints_card (D : Finset (α × α)) : (endpoints D).card ≤ 2*D.card := by
  unfold endpoints
  exact (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans_eq (by ring))

def EdgeDisjoint (a b : α × α) : Prop :=
  a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

instance (a b : α × α) : Decidable (EdgeDisjoint a b) := by
  unfold EdgeDisjoint
  infer_instance

def orderedPairs (D : Finset (α × α)) : Finset ((α × α) × (α × α)) :=
  (D ×ˢ D).filter (fun z ↦ EdgeDisjoint z.1 z.2)

theorem mem_orderedPairs {D : Finset (α × α)} {a b : α × α} :
    (a,b) ∈ orderedPairs D ↔ (a ∈ D ∧ b ∈ D) ∧ EdgeDisjoint a b := by
  simp only [orderedPairs,mem_filter,mem_product]

private def a0 : Fin 4 := 0
private def a1 : Fin 4 := 1
private def a2 : Fin 4 := 2
private def a3 : Fin 4 := 3

def labels {w : ℕ} (D : Finset (α × α)) :=
  {f : Fin 4 ⊕ Fin w → α //
    ((f (.inl a0),f (.inl a1)),(f (.inl a2),f (.inl a3))) ∈ orderedPairs D ∧
    ∀ j : Fin w, f (.inr j) ∈ endpoints D}

theorem nonstar_label_count {w : ℕ} (D : Finset (α × α)) :
    Nat.card (labels (w := w) D) ≤ (orderedPairs D).card * (2*D.card)^w := by
  classical
  let code : labels (w := w) D → ↥(orderedPairs D) × (Fin w → ↥(endpoints D)) := fun f ↦
    (⟨_,f.property.1⟩,fun j ↦ ⟨_,f.property.2 j⟩)
  have hc : Function.Injective code := by
    intro f g h
    apply Subtype.ext
    funext j
    rcases j with i|i
    · fin_cases i
      · exact congrArg (fun z : ↥(orderedPairs D) × (Fin w → ↥(endpoints D)) ↦ z.1.val.1.1) h
      · exact congrArg (fun z : ↥(orderedPairs D) × (Fin w → ↥(endpoints D)) ↦ z.1.val.1.2) h
      · exact congrArg (fun z : ↥(orderedPairs D) × (Fin w → ↥(endpoints D)) ↦ z.1.val.2.1) h
      · exact congrArg (fun z : ↥(orderedPairs D) × (Fin w → ↥(endpoints D)) ↦ z.1.val.2.2) h
    · exact congrArg (fun z : ↥(orderedPairs D) × (Fin w → ↥(endpoints D)) ↦ (z.2 i).val) h
  have H := Nat.card_le_card_of_injective code hc
  have hD : Nat.card ↥(orderedPairs D) = (orderedPairs D).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have hE : Nat.card ↥(endpoints D) = (endpoints D).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,hD,hE] at H
  exact H.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (endpoints_card D) _))

#print axioms nonstar_label_count

end
end KiwiLean.P6b.Exact
