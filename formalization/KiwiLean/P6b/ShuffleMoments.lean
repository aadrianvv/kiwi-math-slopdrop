import Mathlib

/-! Exact first and factorial-second moment counts of uniform shuffle masks. -/
namespace KiwiLean.P6b.TwoPart
open Finset
noncomputable section

variable {V : Type} [DecidableEq V]

open Classical in
theorem shuffle_one_count (A : Finset V) {v : V} (hv : v ∈ A)
    {j : ℕ} (hj : 0 < j) :
    ((A.powersetCard j).filter (fun S ↦ v ∈ S)).card =
      (A.card-1).choose (j-1) := by
  have H := card_filter_powersetCard_subset ({v} : Finset V) A j
    (singleton_subset_iff.mpr hv) (by simpa using (Nat.succ_le_of_lt hj))
  simpa only [singleton_subset_iff,card_singleton] using H

open Classical in
theorem shuffle_two_count (A : Finset V) {v w : V} (hv : v ∈ A) (hw : w ∈ A)
    (hvw : v ≠ w) {j : ℕ} (hj : 2 ≤ j) :
    ((A.powersetCard j).filter (fun S ↦ v ∈ S ∧ w ∈ S)).card =
      (A.card-2).choose (j-2) := by
  have H := card_filter_powersetCard_subset ({v,w} : Finset V) A j
    (insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr hw⟩) (by simpa [card_pair hvw] using hj)
  simpa only [insert_subset_iff,singleton_subset_iff,card_pair hvw] using H

open Classical in
theorem shuffle_first_count {A C : Finset V} (hC : C ⊆ A) {j : ℕ} (hj : 0 < j) :
    ∑ S ∈ A.powersetCard j, (C ∩ S).card =
      C.card * (A.card-1).choose (j-1) := by
  calc
    _ = ∑ S ∈ A.powersetCard j, ∑ v ∈ C, if v ∈ S then 1 else 0 := by
      apply sum_congr rfl
      intro S _
      rw [sum_boole]
      congr
    _ = ∑ v ∈ C, ∑ S ∈ A.powersetCard j, if v ∈ S then 1 else 0 := sum_comm
    _ = _ := by
      trans ∑ _v ∈ C, (A.card-1).choose (j-1)
      · apply sum_congr rfl
        intro v hv
        rw [sum_boole,shuffle_one_count A (hC hv) hj]
        rfl
      · simp [smul_eq_mul]

#print axioms shuffle_first_count
end
end KiwiLean.P6b.TwoPart
