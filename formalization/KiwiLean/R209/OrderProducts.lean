import KiwiLean.R209.CommonOrder
import KiwiLean.R209.FiniteFieldOrders

/-!
# R209: the exact same-index product

Use the affine coordinate bijection and split the dictionary order twice.
The primary and initial coordinates contribute their two LCS lengths;
all field elements of the shared secondary order can be kept.
-/

namespace KiwiLean.R209

variable {p : ℕ} [Fact p.Prime]

/-- At one affine index, the two primary LCSs and the inner LCSs separate
exactly as in §4.1. The factor p counts every common secondary block. -/
theorem commonOrderLength_same_index (i : ZMod p)
    (outerLeft outerRight insideLeft insideRight : ZMod p ≃ Fin p) :
    commonOrderLength (orderKey i outerLeft insideLeft) (orderKey i outerRight insideRight) =
      p * commonOrderLength outerLeft outerRight * commonOrderLength insideLeft insideRight := by
  let secondaryKey : ZMod p → ℕ := ZMod.val
  let tailLeft := fibreOrderKey secondaryKey (fun _ x => insideLeft x)
  let tailRight := fibreOrderKey secondaryKey (fun _ x => insideRight x)
  have leftEq : orderKey i outerLeft insideLeft =
      fibreOrderKey (fun a => outerLeft a) (fun _ => tailLeft) ∘ coordinates i := rfl
  have rightEq : orderKey i outerRight insideRight =
      fibreOrderKey (fun a => outerRight a) (fun _ => tailRight) ∘ coordinates i := rfl
  rw [leftEq, rightEq, commonOrderLength_comp_equiv,
    commonOrderLength_product _ _ outerLeft.injective outerRight.injective]
  have middleKey : Function.Injective secondaryKey := ZMod.val_injective p
  have middleLength : commonOrderLength secondaryKey secondaryKey = p :=
    (commonOrderLength_refl secondaryKey).trans (ZMod.card p)
  have tailLength : commonOrderLength tailLeft tailRight =
      p * commonOrderLength insideLeft insideRight := by
    exact (commonOrderLength_product _ _ middleKey middleKey _ _).trans
      (congrArg (fun n => n * commonOrderLength insideLeft insideRight) middleLength)
  rw [tailLength]
  change commonOrderLength outerLeft outerRight * (p * commonOrderLength insideLeft insideRight) = _
  rw [← Nat.mul_assoc, Nat.mul_comm (commonOrderLength outerLeft outerRight) p]

/-- The different-index comparison as an actual LCS bound, via the
finite increasing-sequence formulation of the primary-cell argument. -/
theorem commonOrderLength_distinct_index {i j : ZMod p} (different : i ≠ j)
    (outerI insideI outerJ insideJ : ZMod p ≃ Fin p) :
    let n := commonOrderLength (orderKey i outerI insideI) (orderKey j outerJ insideJ)
    n ≤ 2 * (2 * p - 1) ∧ n < 4 * p := by
  obtain ⟨f, hf, hg⟩ := exists_strictMono_commonOrderLength
    (orderKey i outerI insideI) (orderKey j outerJ insideJ) (orderKey_injective i outerI insideI)
  exact common_in_distinct_orders_length_bound different f outerI insideI outerJ insideJ hf hg

end KiwiLean.R209
