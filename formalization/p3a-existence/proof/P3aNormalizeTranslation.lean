import KiwiLean.P3aRepresentations
import Mathlib.Data.Nat.Find

namespace KiwiLean.P3a

variable {ι : Type*} [Fintype ι]

def translateRep (w : ι → ℕ) (B : Set ℕ) (a n : ℕ) :
    Rep w B n ≃ Rep w ((fun b : ℕ => b + a) '' B) (n + a * ∑ i, w i) where
  toFun x := ⟨fun i => x.val i + a, fun i => ⟨_, x.property.1 i, rfl⟩, by
    simp only [Nat.mul_add, Finset.sum_add_distrib, x.property.2,
      show (∑ i, w i * a) = a * ∑ i, w i by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _]⟩
  invFun y := ⟨fun i => y.val i - a, fun i => by
    obtain ⟨b,hb,he⟩ := y.property.1 i
    change b + a = y.val i at he
    change y.val i - a ∈ B
    rwa [← he, Nat.add_sub_cancel], by
    have h (i : ι) : y.val i = y.val i - a + a := by
      obtain ⟨b,_,he⟩ := y.property.1 i
      change b + a = y.val i at he
      rw [← he, Nat.add_sub_cancel]
    have he := y.property.2
    conv at he => lhs; arg 2; ext i; rw [h i]
    simpa only [Nat.mul_add, Finset.sum_add_distrib,
      show (∑ i, w i * a) = a * ∑ i, w i by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _,
      Nat.add_left_inj] using he⟩
  left_inv x := Subtype.ext (funext fun _ => Nat.add_sub_cancel _ _)
  right_inv y := Subtype.ext (funext fun i => by
    obtain ⟨b,_,he⟩ := y.property.1 i
    change b + a = y.val i at he
    change y.val i - a + a = y.val i
    rw [← he, Nat.add_sub_cancel])

theorem normalized_eventual_counts_translate {w : ι → ℕ} {A : Set ℕ}
    (hne : A.Nonempty) {N c : ℕ} (h : ∀ n ≥ N, repCount w A n = c) :
    ∃ B : Set ℕ, 0 ∈ B ∧ ∀ n ≥ N, repCount w B n = c := by
  classical
  have hex : ∃ a : ℕ, a ∈ A := hne
  let a := Nat.find hex
  let B : Set ℕ := {b | b + a ∈ A}
  have ha : a ∈ A := Nat.find_spec hex
  have he : (fun b : ℕ => b + a) '' B = A := by
    ext x
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact hb
    · intro hx
      have hax : a ≤ x := Nat.find_min' hex hx
      refine ⟨x-a, ?_, Nat.sub_add_cancel hax⟩
      change x - a + a ∈ A
      rwa [Nat.sub_add_cancel hax]
  refine ⟨B, by simpa [B] using ha, fun n hn => ?_⟩
  calc
    repCount w B n = repCount w ((fun b : ℕ => b+a) '' B) (n + a * ∑ i, w i) :=
      Nat.card_congr (translateRep w B a n)
    _ = c := he.symm ▸ h _ (by omega)

#print axioms normalized_eventual_counts_translate
end KiwiLean.P3a
