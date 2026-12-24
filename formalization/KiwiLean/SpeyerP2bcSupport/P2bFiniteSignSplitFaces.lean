module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignIndependenceCochain

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators
variable {E : Type*} [DecidableEq E]

def deleteFaces (F : Finset E → Prop) (e : E) (S : Finset E) : Prop :=
  F S ∧ e ∉ S

def contractFaces (F : Finset E → Prop) (e : E) (S : Finset E) : Prop :=
  F (insert e S) ∧ e ∉ S

omit [DecidableEq E] in
theorem deleteFaces_down {F : Finset E → Prop}
    (down : ∀ {S T}, T ⊆ S → F S → F T) {e : E} {S T : Finset E}
    (h : T ⊆ S) (hs : deleteFaces F e S) : deleteFaces F e T :=
  ⟨down h hs.1,fun he=>hs.2 (h he)⟩

theorem contractFaces_down {F : Finset E → Prop}
    (down : ∀ {S T}, T ⊆ S → F S → F T) {e : E} {S T : Finset E}
    (h : T ⊆ S) (hs : contractFaces F e S) : contractFaces F e T :=
  ⟨down (Finset.insert_subset_insert _ h) hs.1,fun he=>hs.2 (h he)⟩

abbrev includeDelete {F : Finset E → Prop} {e : E} {n : ℕ}
    (S : FacesAt (deleteFaces F e) n) : FacesAt F n :=
  ⟨S.val,S.property.1.1,S.property.2⟩

abbrev includeContract {F : Finset E → Prop} {e : E} {n : ℕ}
    (S : FacesAt (contractFaces F e) n) : FacesAt F (n+1) :=
  ⟨insert e S.val,S.property.1.1,by rw [Finset.card_insert_of_notMem S.property.1.2,S.property.2]⟩

/-- Finite face coordinates split into the faces avoiding e and those
containing e, with the latter reindexed by contraction. -/
noncomputable def faceSplit (F : Finset E → Prop) (e : E) (n : ℕ) :
    FacesAt F (n+1) ≃ FacesAt (deleteFaces F e) (n+1) ⊕ FacesAt (contractFaces F e) n where
  toFun S := if h : e ∈ S.val then
      Sum.inr ⟨S.val.erase e,⟨by simpa only [Finset.insert_erase h] using S.property.1,Finset.notMem_erase _ _⟩,
        by rw [Finset.card_erase_of_mem h,S.property.2]; omega⟩
    else Sum.inl ⟨S.val,⟨S.property.1,h⟩,S.property.2⟩
  invFun := Sum.elim includeDelete includeContract
  left_inv S := by
    dsimp
    split
    · exact Subtype.ext (Finset.insert_erase (by assumption))
    · rfl
  right_inv a := by
    rcases a with S|S
    · dsimp [Sum.elim]
      rw [dite_eq_right S.property.1.2]
    · dsimp [Sum.elim]
      rw [dite_eq_left (Finset.mem_insert_self _ _)]
      congr 1
      exact Subtype.ext (Finset.erase_insert S.property.1.2)

#print axioms faceSplit
end KiwiLean.Speyer.Structure.Cells
