import KiwiLean.Wave5_7.Rooted
import KiwiLean.Wave5_7.Bags

namespace KiwiLean.Wave5_7

open scoped Classical
variable {T : Type*} {D : RootedIndex T}

namespace RootedCore
variable (C : RootedCore D)

theorem parent_crossings (t : T) (htR : t ≠ D.root)
    (hne : C.colour t ≠ C.colour (D.parent t)) :
    (t ∈ C.boundary (C.colour t) ∨ D.parent t ∈ C.boundary (C.colour t)) ∧
    (t ∈ C.boundary (C.colour (D.parent t)) ∨ D.parent t ∈ C.boundary (C.colour (D.parent t))) := by
  let p := D.parent t
  change C.colour t ≠ C.colour p at hne
  change (_ ∨ p ∈ C.boundary (C.colour t)) ∧
    (t ∈ C.boundary (C.colour p) ∨ p ∈ C.boundary (C.colour p))
  by_cases ht : t ∈ C.active
  · have hAP : p ∈ C.active := C.parentActive t ht htR
    by_cases hTC : t ∈ C.core
    · rw [C.core_coloured t hTC]
      refine ⟨Or.inl (Finset.mem_singleton_self _),?_⟩
      by_cases hPC : p ∈ C.core
      · rw [C.core_coloured p hPC]
        exact Or.inr (Finset.mem_singleton_self _)
      · rw [C.colour_of_active_noncore p hAP hPC]
        refine Or.inl ?_
        have hchild := C.child_eq ⟨p,hAP⟩ ⟨t,ht⟩ hPC htR rfl
        simp [boundary,C.downCore_eq_child ⟨p,hAP⟩ hPC,hchild,C.downCore_of_mem ⟨t,ht⟩ hTC]
    · rw [C.colour_of_active_noncore t ht hTC]
      by_cases hPC : p ∈ C.core
      · rw [C.core_coloured p hPC]
        refine ⟨Or.inr ?_,Or.inr (Finset.mem_singleton_self _)⟩
        have h1 := C.bridge_up (⟨t,ht⟩ : C.Active) hTC
        have h2 := C.upCore_eq_parent hTC
        change p ∈ ({(C.downCore ⟨t,ht⟩).val, (C.upCore (D.parent (C.downCore ⟨t,ht⟩).val)).val} : Finset T)
        rw [h1,h2,C.upCore_eq_of_core hPC]
        simp
      · exfalso
        apply hne
        have hchild := C.child_eq ⟨p,hAP⟩ ⟨t,ht⟩ hPC htR rfl
        rw [C.colour_of_active_noncore t ht hTC, C.colour_of_active_noncore p hAP hPC,
          C.downCore_eq_child ⟨p,hAP⟩ hPC,hchild]
  · by_cases hPC : p ∈ C.core
    · rw [C.colour_inactive_parent_core t ht hPC,C.core_coloured p hPC]
      exact ⟨Or.inr (Finset.mem_singleton_self _),Or.inr (Finset.mem_singleton_self _)⟩
    · exact (hne (C.colour_inactive_eq_parent_of_noncore t ht hPC)).elim

def rootedAdj (D : RootedIndex T) (a b : T) : Prop :=
  (a ≠ D.root ∧ D.parent a = b) ∨ (b ≠ D.root ∧ D.parent b = a)

theorem rooted_boundary_cross (a b : T) (hab : rootedAdj D a b) (hne : C.colour a ≠ C.colour b) :
    a ∈ C.boundary (C.colour a) ∨ b ∈ C.boundary (C.colour a) := by
  rcases hab with ⟨hr,rfl⟩ | ⟨hr,rfl⟩
  · exact (C.parent_crossings a hr hne).1
  · exact (C.parent_crossings b hr (Ne.symm hne)).2.elim Or.inr Or.inl

theorem boundary_card (i : C.Colour) : (C.boundary i).card ≤ 2 := by
  rcases i with t | t | t
  · simp [boundary]
  · simp [boundary]
  · exact (Finset.card_insert_le _ _).trans (by simp)

theorem home_in_boundary {t : T} (ht : t ∈ C.core) : t ∈ C.boundary (C.colour t) := by
  rw [C.core_coloured t ht]
  exact Finset.mem_singleton_self _

end RootedCore

end KiwiLean.Wave5_7
