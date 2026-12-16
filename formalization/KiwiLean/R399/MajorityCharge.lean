import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! R399 §6: symmetrizing the predictions costs at most twice the
original discrepancy budget. This is the counting part of the proof:
every changed target block has at least half the pairs disagreeing
with the old prediction. Charge these pairs to the source rows. -/

open Finset
open scoped Classical BigOperators

namespace KiwiLean.R399

variable {I J P : Type*} [DecidableEq P]

theorem majority_changed_count (E : Finset I) (hE : E.Nonempty)
    (T : Finset J) (part : J → P) (changed : Finset P) (bad : I → J → Prop) (M : ℕ)
    (budget : ∀ i ∈ E, (T.filter (bad i)).card ≤ M)
    (majority : ∀ p ∈ changed,
      E.card * (T.filter (fun j => part j = p)).card ≤
        2 * ∑ i ∈ E, (T.filter (fun j => part j = p ∧ bad i j)).card) :
    (T.filter (fun j => part j ∈ changed)).card ≤ 2*M := by
  classical
  have split (p : J → Prop) (dec : DecidablePred p) :
      ∑ b ∈ changed, (T.filter (fun j => part j = b ∧ p j)).card =
        (T.filter (fun j => part j ∈ changed ∧ p j)).card := by
    calc
      _ = ∑ b ∈ changed, ∑ j ∈ T, (if part j = b ∧ p j then 1 else 0 : ℕ) := by
        simp
      _ = ∑ j ∈ T, ∑ b ∈ changed, (if part j = b ∧ p j then 1 else 0 : ℕ) := sum_comm
      _ = ∑ j ∈ T, (if part j ∈ changed ∧ p j then 1 else 0 : ℕ) := by
        apply sum_congr rfl
        intro j _
        by_cases h : p j <;> simp [h,eq_comm]
      _ = _ := sum_boole _ _
  have split_all : ∑ p ∈ changed, (T.filter (fun j => part j = p)).card =
      (T.filter (fun j => part j ∈ changed)).card := by
    simpa using split (fun _ => True) inferInstance
  have bound :
      E.card * (T.filter (fun j => part j ∈ changed)).card ≤ E.card * (2*M) := by
    calc
      _ = ∑ p ∈ changed, E.card * (T.filter (fun j => part j = p)).card := by
        rw [← split_all,mul_sum]
      _ ≤ ∑ p ∈ changed, 2 * ∑ i ∈ E,
          (T.filter (fun j => part j = p ∧ bad i j)).card :=
        sum_le_sum majority
      _ = 2 * ∑ i ∈ E, (T.filter (fun j => part j ∈ changed ∧ bad i j)).card := by
        rw [← mul_sum, sum_comm]
        congr 1
        exact sum_congr rfl (fun i _ => split (bad i) inferInstance)
      _ ≤ 2 * ∑ _i ∈ E, M := by
        apply Nat.mul_le_mul_left
        apply sum_le_sum
        intro i hi
        apply le_trans _ (budget i hi)
        apply card_le_card
        intro j hj
        obtain ⟨hj, -, hb⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj,hb⟩
      _ = _ := by simp [Nat.mul_left_comm]
  exact (Nat.le_of_mul_le_mul_left bound (card_pos.mpr hE))

#print axioms majority_changed_count

end KiwiLean.R399
