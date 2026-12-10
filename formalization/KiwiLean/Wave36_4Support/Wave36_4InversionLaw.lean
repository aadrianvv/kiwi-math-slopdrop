module

public import KiwiLean.Wave36_4Support.Wave36_4InsertionMean

@[expose] public section

open scoped BigOperators
namespace KiwiLean.Wave36_4

/-- A permutation's minimum eligible first value and maximum eligible
first value, converted to one-based ranks. -/
noncomputable def minimumValue {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) : ℕ :=
  (σ (rightmost σ)).val+1

noncomputable def maximumValue {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) : ℕ :=
  (rightmost σ.symm).val+1

theorem maximumValue_dominates_minimum {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    minimumValue σ ≤ maximumValue σ := by
  have H := rightmost_max σ.symm ((firstCandidate_inverse σ _).mpr (rightmost_candidate σ))
  exact Nat.succ_le_succ H

theorem maximumValue_attained {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    ∃ r, FirstCandidate σ r ∧ (σ r).val+1 = maximumValue σ := by
  refine ⟨σ.symm (rightmost σ.symm),?_ ,?_⟩
  · have H := (firstCandidate_inverse σ (σ.symm (rightmost σ.symm))).mp
    apply H
    simpa using rightmost_candidate σ.symm
  · simp [maximumValue]

/-- Equality in law on the actual finite sample space, written as
equality of sums for any bounded test (boundedness is automatic here). -/
theorem inversion_preserves_uniform_law {n : ℕ} [NeZero n] (g : ℕ → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), g (maximumValue σ)) =
      ∑ σ : Equiv.Perm (Fin n), g ((rightmost σ).val+1) := by
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.inv _
  exact Fintype.sum_equiv e _ _ (fun σ => rfl)

#print axioms inversion_preserves_uniform_law
end KiwiLean.Wave36_4
