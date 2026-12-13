import KiwiLean.P6b.ExactWordEndCounts
import KiwiLean.P6b.ExactWordCoding

/-! Any collection of interleavings with v touched slots has at most the
number of possible descriptions. No identity assignments are used here. -/
namespace KiwiLean.P6b.ExactWordInversion

open Finset
noncomputable section

variable {m : ℕ → ℕ} {n k v : ℕ}

theorem interleaving_description_bound (U : Set (Slot m ≃ Fin n))
    (hU : ∀ u : U, respects u.val)
    (E : ∀ u : U, Fin v ≃ touched u.val)
    (hE : ∀ u : U, StrictMono fun j ↦ u.val (E u j).val)
    (hlen : ∀ (u : U) (a : ℕ), (leftSlots u.val a).card ≤ v ∧ (rightSlots u.val a).card ≤ v)
    (hcover : ∀ (u : U) (j : Fin v), (E u j).val.1 < k)
    (hm : ∀ a ≥ k, m a = 0) :
    Nat.card U ≤ (v+1)^(2*k)*k^v := by
  let code : U → Description k v := fun u ↦
    (fun a ↦ (⟨(leftSlots u.val a).card,Nat.lt_succ_of_le (hlen u a).1⟩,
      ⟨(rightSlots u.val a).card,Nat.lt_succ_of_le (hlen u a).2⟩),
     fun j ↦ ⟨(E u j).val.1,hcover u j⟩)
  have hc : Function.Injective code := by
    intro u w hw
    have H (a : ℕ) :
        (leftSlots u.val a).card = (leftSlots w.val a).card ∧
        (rightSlots u.val a).card = (rightSlots w.val a).card := by
      by_cases ha : a < k
      · exact ⟨congrArg (fun z : Description k v ↦ (z.1 ⟨a,ha⟩).1.val) hw,
          congrArg (fun z : Description k v ↦ (z.1 ⟨a,ha⟩).2.val) hw⟩
      · have hb : m a = 0 := hm a (Nat.le_of_not_gt ha)
        have _ : IsEmpty (Fin (m a)) := by rw [hb]; infer_instance
        simp [Finset.eq_empty_of_isEmpty]
    have ht := touched_of_end_counts u.val w.val (hU u) (hU w) (fun a ↦ (H a).1)
      (fun a ↦ (H a).2)
    let G := (E w).trans (Set.equivOfEq ht.symm)
    have hG : ∀ j, (G j).val = (E w j).val := fun _ ↦ rfl
    apply Subtype.ext
    apply recover_from_colors u.val w.val (hU u) (hU w) (E u) G (hE u)
    · intro a b hab
      simpa only [hG] using hE w hab
    · intro j
      rw [hG]
      exact congrArg (fun z : Description k v ↦ (z.2 j).val) hw
    · intro a b h
      exact ⟨Or.inr ⟨b,h⟩,Or.inl ⟨a,h⟩⟩
    · intro a b h
      rw [ht]
      exact ⟨Or.inr ⟨b,h⟩,Or.inl ⟨a,h⟩⟩
  let _ : Finite (Description k v) := by unfold Description; infer_instance
  rw [← description_card k v]
  exact Nat.card_le_card_of_injective code hc

#print axioms interleaving_description_bound

end
end KiwiLean.P6b.ExactWordInversion
