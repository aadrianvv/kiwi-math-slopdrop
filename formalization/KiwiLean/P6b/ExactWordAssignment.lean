import Mathlib

/-! Exact probability of a prescribed assignment to distinct positions
in a uniformly permuted block. -/
namespace KiwiLean.P6b.ExactWordAssignment

open Equiv Finset
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

def Fixed (S : Finset α) := {σ : Equiv.Perm α // ∀ x ∈ S, σ x = x}

def Assign (S : Finset α) (f : α → α) := {σ : Equiv.Perm α // ∀ x ∈ S, σ x = f x}

private def fixedEquiv (S : Finset α) :
    Equiv.Perm {x // x ∉ S} ≃ Fixed S :=
  Equiv.ofBijective
    (fun p ↦ ⟨Equiv.Perm.ofSubtype p,fun x hx ↦
      Equiv.Perm.ofSubtype_apply_of_not_mem p (not_not_intro hx)⟩) (by
    constructor
    · intro p q h
      exact Equiv.Perm.ofSubtype_injective (congrArg Subtype.val h)
    · intro p
      have hh (x : α) : p.val x ∉ S ↔ x ∉ S := by
        have h₁ : p.val x ∈ S → x ∈ S := by
          intro hx
          have he : x = p.val x := p.val.injective (p.property _ hx).symm
          rwa [he]
        have h₂ : x ∈ S → p.val x ∈ S := by
          intro hx
          rwa [p.property _ hx]
        exact not_congr ⟨h₁,h₂⟩
      refine ⟨Equiv.Perm.subtypePerm p.val hh,Subtype.ext ?_⟩
      exact Equiv.Perm.ofSubtype_subtypePerm hh (fun x hx hS ↦ hx (p.property x hS)))

def assignmentEquiv (S : Finset α) (f : α → α) (r : Assign S f) :
    Assign S f ≃ Fixed S where
  toFun p := ⟨p.val.trans r.val.symm,fun x hx ↦ by
    change r.val.symm (p.val x) = x
    rw [p.property _ hx,← r.property _ hx,Equiv.symm_apply_apply]⟩
  invFun p := ⟨p.val.trans r.val,fun x hx ↦ by
    change r.val (p.val x) = f x
    rw [p.property _ hx,r.property _ hx]⟩
  left_inv p := Subtype.ext (Equiv.ext fun x ↦ r.val.apply_symm_apply (p.val x))
  right_inv p := Subtype.ext (Equiv.ext fun x ↦ r.val.symm_apply_apply (p.val x))

theorem card_assign_of_exists (S : Finset α) (f : α → α) (r : Assign S f) :
    Nat.card (Assign S f) = (Fintype.card α - S.card).factorial := by
  rw [Nat.card_congr (assignmentEquiv S f r), ← Nat.card_congr (fixedEquiv S),
    Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  rw [Fintype.card_coe]

theorem card_assign_le (S : Finset α) (f : α → α) :
    Nat.card (Assign S f) ≤ (Fintype.card α - S.card).factorial := by
  classical
  by_cases h : Nonempty (Assign S f)
  · exact (card_assign_of_exists S f (Classical.choice h)).le
  · have _ : IsEmpty (Assign S f) := not_nonempty_iff.mp h
    simp

theorem card_assign_of_injOn (S : Finset α) (f : α → α) (hf : Set.InjOn f S) :
    Nat.card (Assign S f) = (Fintype.card α - S.card).factorial := by
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair
    (fun a : S ↦ a.val) (fun a : S ↦ f a.val)
    Subtype.val_injective (fun a b h ↦ Subtype.ext (hf a.property b.property h))
  exact card_assign_of_exists S f ⟨p,fun x hx ↦ hp ⟨x,hx⟩⟩

#print axioms card_assign_of_injOn
#print axioms card_assign_le

end
end KiwiLean.P6b.ExactWordAssignment
