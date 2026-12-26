module

public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped BigOperators Classical

section
variable {E A : Type*} [DecidableEq E] [AddCommGroup A]

theorem sum_distinct_pair_cancel (S : Finset E) (f : E → E → A)
    (h : ∀ i j, f i j + f j i = 0) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [Finset.sum_insert he, Finset.erase_insert he]
    have H : ∀ i∈S, (insert e S).erase i = insert e (S.erase i) := by
      intro i hi
      have ne : e ≠ i := fun hs=>he (hs.symm ▸ hi)
      exact Finset.erase_insert_of_ne ne
    have H' : (∑ i∈S, ∑ j∈(insert e S).erase i,f i j) =
        ∑ i∈S,(f i e + ∑ j∈S.erase i,f i j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [H i hi,Finset.sum_insert (fun h=>he (Finset.mem_of_mem_erase h))]
    rw [H',Finset.sum_add_distrib,ih,add_zero,←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    exact h e i
end

section
variable {E : Type*} [DecidableEq E]

abbrev FacesAt (F : Finset E → Prop) (n : ℕ) := {S : Finset E // F S ∧ S.card = n}
abbrev FaceCochain (F : Finset E → Prop) (n : ℕ) := FacesAt F n → ZMod 2

abbrev eraseFace (F : Finset E → Prop) (down : ∀ {S T}, T ⊆ S → F S → F T)
    {n : ℕ} (S : FacesAt F (n+1)) (e : E) (he : e ∈ S.val) : FacesAt F n :=
  ⟨S.val.erase e, down (Finset.erase_subset _ _) S.property.1,
    by rw [Finset.card_erase_of_mem he,S.property.2]; omega⟩

noncomputable def faceCochainD (F : Finset E → Prop) (down : ∀ {S T}, T ⊆ S → F S → F T)
    (n : ℕ) : FaceCochain F n →ₗ[ZMod 2] FaceCochain F (n+1) where
  toFun x S := ∑ e : S.val, x (eraseFace F down S e e.property)
  map_add' x y := by
    funext S
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' a x := by
    funext S
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem faceCochainD_square_zero (F : Finset E → Prop) (down : ∀ {S T}, T ⊆ S → F S → F T)
    (n : ℕ) (x : FaceCochain F n) :
    faceCochainD F down (n+1) (faceCochainD F down n x) = 0 := by
  funext S
  let f (i j : E) : ZMod 2 :=
    if h : F ((S.val.erase i).erase j) ∧ ((S.val.erase i).erase j).card=n
    then x ⟨_,h⟩ else 0
  have hf (i j : E) : f i j = f j i := by
    have H : (S.val.erase i).erase j = (S.val.erase j).erase i := Finset.erase_right_comm
    unfold f
    split <;> split
    · exact congrArg x (Subtype.ext H)
    · rename_i h hn
      exact False.elim (hn (H ▸ h))
    · rename_i hn h
      exact False.elim (hn (H.symm ▸ h))
    · rfl
  change (∑ i : S.val, ∑ j : (eraseFace F down S i i.property).val,
    x (eraseFace F down (eraseFace F down S i i.property) j j.property)) = 0
  have W : (∑ i : S.val, ∑ j : (eraseFace F down S i i.property).val,
      x (eraseFace F down (eraseFace F down S i i.property) j j.property)) =
      ∑ i ∈ S.val, ∑ j ∈ S.val.erase i, f i j := by
    conv_rhs => rw [←Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro i _
    conv_rhs => rw [←Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    rw [dite_eq_left (eraseFace F down (eraseFace F down S i i.property) j j.property).property]
  rw [W]
  apply sum_distinct_pair_cancel
  intro i j
  rw [hf i j,←two_mul]
  change ((↑(2:ℕ) : ZMod 2) * _) = 0
  rw [ZMod.natCast_self,zero_mul]
end

#print axioms faceCochainD_square_zero
end KiwiLean.Speyer.Structure.Cells
