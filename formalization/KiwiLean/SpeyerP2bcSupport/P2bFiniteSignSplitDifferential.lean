module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignSplitFaces

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators
variable {E : Type*} [DecidableEq E]

def restrictDelete {F : Finset E → Prop} (e : E) {n : ℕ} (x : FaceCochain F n) :
    FaceCochain (deleteFaces F e) n :=
  fun S=>x (includeDelete S)

def restrictContract {F : Finset E → Prop} (e : E) {n : ℕ} (x : FaceCochain F (n+1)) :
    FaceCochain (contractFaces F e) n :=
  fun S=>x (includeContract S)

theorem restrictDelete_D {F : Finset E → Prop}
    (down : ∀ {S T}, T ⊆ S → F S → F T) (e : E) (n : ℕ) (x : FaceCochain F n) :
    restrictDelete e (faceCochainD F down n x) =
     faceCochainD (deleteFaces F e) (deleteFaces_down down) n (restrictDelete e x) := rfl

abbrev unmarkFace {F : Finset E → Prop}
    (down : ∀ {S T}, T ⊆ S → F S → F T) {e : E} {n : ℕ}
    (S : FacesAt (contractFaces F e) n) : FacesAt F n :=
  ⟨S.val, down (Finset.subset_insert _ _) S.property.1.1,S.property.2⟩

theorem restrictContract_D {F : Finset E → Prop}
    (down : ∀ {S T}, T ⊆ S → F S → F T) (e : E) (n : ℕ) (x : FaceCochain F (n+1))
    (S : FacesAt (contractFaces F e) (n+1)) :
    restrictContract e (faceCochainD F down (n+1) x) S = x (unmarkFace down S) +
       faceCochainD (contractFaces F e) (contractFaces_down down) n (restrictContract e x) S := by
  let G (i : E) : ZMod 2 :=
    if h : F ((insert e S.val).erase i) ∧ ((insert e S.val).erase i).card=n+1
    then x ⟨_,h⟩ else 0
  change (∑ i : ↥(insert e S.val), x (eraseFace F down (includeContract S) i i.property)) =
     x (unmarkFace down S) + ∑ i : S.val, x (includeContract
       (eraseFace (contractFaces F e) (contractFaces_down down) S i i.property))
  have W : (∑ i : ↥(insert e S.val), x (eraseFace F down (includeContract S) i i.property)) =
      ∑ i ∈ insert e S.val,G i := by
    conv_rhs => rw [←Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro i _
    unfold G
    rw [dite_eq_left (eraseFace F down (includeContract S) i i.property).property]
  rw [W,Finset.sum_insert S.property.1.2]
  congr 1
  · have H : F ((insert e S.val).erase e) ∧ ((insert e S.val).erase e).card=n+1 := by
      rw [Finset.erase_insert S.property.1.2]
      exact (unmarkFace down S).property
    unfold G
    rw [dite_eq_left H]
    exact congrArg x (Subtype.ext (Finset.erase_insert S.property.1.2))
  · conv_lhs => rw [←Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro i _
    have hi : e ≠ (i : E) := by
      intro h
      have hx : (i : E) ∈ S.val := i.property
      exact S.property.1.2 ((congrArg (fun z : E => z ∈ S.val) h).mpr hx)
    have hV : (insert e S.val).erase i = insert e (S.val.erase i) := Finset.erase_insert_of_ne hi
    have H : F ((insert e S.val).erase i) ∧ ((insert e S.val).erase i).card=n+1 := by
      rw [hV]
      exact (includeContract (eraseFace (contractFaces F e) (contractFaces_down down) S i i.property)).property
    unfold G
    rw [dite_eq_left H]
    exact congrArg x (Subtype.ext hV)

#print axioms restrictDelete_D
#print axioms restrictContract_D
end KiwiLean.Speyer.Structure.Cells
