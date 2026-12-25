import KiwiLean.R420.ExpectedInertiaRecurrence

/-! # Cancellation of the whole signed-jump correction
Matching the actual positive and negative changes with the face polynomial
is an equivalence of exact integer-valued index predictions, in either
direction across the wall, including the no-change degrees. -/
namespace KiwiLean.R420.Wall
set_option autoImplicit false

theorem expected_before {h g : ℕ→ℤ} {i : ℕ} (same : ∀ j ≤ i,g j=h j) :
    expectedPositive g i=expectedPositive h i ∧
    expectedNegative g i=expectedNegative h i := by
  have eq (j : ℕ) (hle : j ≤ i) : primitiveCount g j=primitiveCount h j := by
    unfold primitiveCount
    rw [same _ hle,same _ (by omega : j-1 ≤ i)]
  constructor <;> apply Finset.sum_congr rfl <;> intro j hj <;>
    rw [eq j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

theorem expected_step_all {h g : ℕ→ℤ} (i k : ℕ)
    (step : ∀j ≤ i,g j=h j+if k≤j then 1 else 0) :
    expectedPositive g i=expectedPositive h i+(if k≤ i ∧ (i-k)%2=0 then 1 else 0) ∧
    expectedNegative g i=expectedNegative h i+(if k≤ i ∧ (i-k)%2=1 then 1 else 0) := by
  by_cases hit : k≤ i
  · simpa only [hit,true_and] using expected_change hit step
  have same (j : ℕ) (hj : j ≤ i) : g j=h j := by
    have no : ¬k≤j := by omega
    simpa [no] using step j hj
  simpa only [hit,false_and,ite_false,add_zero] using expected_before same

theorem predicted_iff {p q p' q' : ℕ} {h g : ℕ→ℤ} (i k : ℕ)
    (step : ∀j ≤ i,g j=h j+if k≤j then 1 else 0)
    (pos : p'=p+if k≤ i ∧ (i-k)%2=0 then 1 else 0)
    (neg : q'=q+if k≤ i ∧ (i-k)%2=1 then 1 else 0) :
    ((p' : ℤ)=expectedPositive g i ∧ (q' : ℤ)=expectedNegative g i) ↔
    ((p : ℤ)=expectedPositive h i ∧ (q : ℤ)=expectedNegative h i) := by
  obtain ⟨a,b⟩ := expected_step_all i k step
  rw [pos,neg,a,b]
  split_ifs <;> push_cast <;> omega

#print axioms predicted_iff
end KiwiLean.R420.Wall
