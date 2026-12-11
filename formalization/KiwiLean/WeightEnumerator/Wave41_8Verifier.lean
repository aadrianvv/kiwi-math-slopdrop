import KiwiLean.WeightEnumerator.Wave41_8Matrix

namespace KiwiLean.Wave41_8
open scoped BigOperators Classical
noncomputable section

abbrev PaddedBits (n l : ℕ) := {u : Mask (Fin n) // ∀ j, l≤j.val → u j=0}

def paddedEquiv {n l : ℕ} (h : l≤n) : PaddedBits n l ≃ Mask (Fin l) where
  toFun u j := u.val ⟨j.val,j.isLt.trans_le h⟩
  invFun v := ⟨fun j => if hj : j.val<l then v ⟨j.val,hj⟩ else 0,
    fun j hj => dite_eq_right (not_lt_of_ge hj)⟩
  left_inv := by
    intro u
    apply Subtype.ext
    funext j
    by_cases hj : j.val<l
    · simp [hj]
    · simpa [hj] using (u.prop j (not_lt.mp hj)).symm
  right_inv := by
    intro v
    funext j
    simp [j.isLt]

theorem paddedBits_card {n l : ℕ} (h : l≤n) :
    Nat.card (PaddedBits n l)=2^l := by
  rw [Nat.card_congr (paddedEquiv h),Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin]

theorem weight_le_dimension {I : Type*} [Fintype I] (v : Mask I) :
    weight v≤Fintype.card I := by
  classical
  simpa only [weight,Nat.card_eq_fintype_card (α:=I)] using
    (Nat.card_le_card_of_injective (fun i : {i // v i=1} => i.val) Subtype.val_injective)

def CountingWitnesses {I M : Type*} [Fintype I] (enc : M → Mask I) (t : ℕ) :=
  Σ m : M,PaddedBits (t*Fintype.card I) (t*weight (enc m))

theorem accepted_witness_count {I M : Type*} [Fintype I] [Fintype M] (enc : M → Mask I) (t : ℕ) :
    Nat.card (CountingWitnesses enc t)=∑ m : M,(2^t)^(weight (enc m)) := by
  classical
  unfold CountingWitnesses
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro m _
  rw [paddedBits_card (Nat.mul_le_mul_left t (weight_le_dimension _)),pow_mul]

#print axioms accepted_witness_count
end
end KiwiLean.Wave41_8
