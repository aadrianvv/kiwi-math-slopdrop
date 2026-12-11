import KiwiLean.Wave5_7.Components
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace KiwiLean.Wave5_7

open Relation Finset
variable {V E : Type*} (ends : E → V × V)

def Feasible (S : Finset E) (A : Finset V) (n : ℕ) : Prop :=
  ∃ T : Finset E, T ⊆ S ∧ connects ends T A ∧ T.card = n

noncomputable def best (S : Finset E) (A : Finset V) (L : ℕ) : Finset E := by
  classical
  exact if h : ∃ n, Feasible ends S A n ∧ n ≤ L
    then Classical.choose ((Nat.find_spec h).1) else ∅

theorem best_spec {S : Finset E} {A : Finset V} {L : ℕ} {T : Finset E}
    (ht : T ⊆ S) (hA : connects ends T A) (hn : T.card ≤ L) :
    best ends S A L ⊆ S ∧ connects ends (best ends S A L) A ∧
      (best ends S A L).card ≤ T.card := by
  classical
  let h : ∃ n, Feasible ends S A n ∧ n ≤ L := ⟨T.card,⟨T,ht,hA,rfl⟩,hn⟩
  rw [best,dite_eq_left h]
  have H := Classical.choose_spec ((Nat.find_spec h).1)
  exact ⟨H.1,H.2.1,H.2.2.symm ▸ Nat.find_min' h ⟨⟨T,ht,hA,rfl⟩,hn⟩⟩

theorem best_subset_card (S : Finset E) (A : Finset V) (L : ℕ) :
    best ends S A L ⊆ S ∧ (best ends S A L).card ≤ L := by
  classical
  rw [best]
  split
  · rename_i h
    have H := Classical.choose_spec ((Nat.find_spec h).1)
    exact ⟨H.1,H.2.2.symm ▸ (Nat.find_spec h).2⟩
  · simp

noncomputable def retainInterface (S : Finset E) (A : Finset V) (L : ℕ) : Finset E := by
  classical
  exact A.powerset.biUnion (fun B => best ends S B L)

theorem best_subset_retain {S : Finset E} {A B : Finset V} {L : ℕ} (h : B ⊆ A) :
    best ends S B L ⊆ retainInterface ends S A L := by
  classical
  intro e he
  exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_powerset.mpr h, he⟩

theorem retainInterface_subset (S : Finset E) (A : Finset V) (L : ℕ) :
    retainInterface ends S A L ⊆ S := by
  classical
  intro e he
  obtain ⟨B,_,hB⟩ := Finset.mem_biUnion.mp he
  exact (best_subset_card ends S B L).1 hB

theorem retainInterface_card (S : Finset E) (A : Finset V) (L : ℕ) :
    (retainInterface ends S A L).card ≤ 2^A.card * L := by
  classical
  unfold retainInterface
  rw [← Finset.card_powerset A]
  exact Finset.card_biUnion_le_card_mul _ _ _ (fun B _ => (best_subset_card ends S B L).2)

#print axioms retainInterface_card
end KiwiLean.Wave5_7
