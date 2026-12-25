import KiwiLean.R420.FlipInertiaCount

/-! # The expected signed inertia satisfies the primitive-sign recurrence

This is an integer identity for every Hilbert vector; it needs no
monotonicity or parity assumptions on the dimensions. It is the exact
recurrence in the genuine face-ring raw_primitive_iff. -/
namespace KiwiLean.R420.Wall
open scoped BigOperators
set_option autoImplicit false

theorem expected_succ (h : ℕ→ℤ) (i : ℕ) :
    expectedNegative h (i+1)=expectedPositive h i ∧
    expectedPositive h (i+1)=expectedNegative h i+primitiveCount h (i+1) := by
  constructor
  · rw [expectedNegative,expectedPositive,Finset.sum_range_succ]
    simp only [Nat.sub_self,Nat.zero_mod,zero_ne_one,ite_false,add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have le : j≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have parity : (i+1-j)%2=1 ↔ (i-j)%2=0 := by omega
    simp only [parity]
  · rw [expectedPositive,expectedNegative,Finset.sum_range_succ]
    simp only [Nat.sub_self,Nat.zero_mod]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have le : j≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have parity : (i+1-j)%2=0 ↔ (i-j)%2=1 := by omega
    simp only [parity]

theorem expected_initial (h : ℕ→ℤ) : expectedPositive h 0=h 0 ∧ expectedNegative h 0=0 := by
  simp [expectedPositive,expectedNegative,primitiveCount]

theorem expected_sum (h : ℕ→ℤ) (i : ℕ) : expectedPositive h i+expectedNegative h i=h i := by
  induction i with
  | zero => rw [(expected_initial h).1,(expected_initial h).2,add_zero]
  | succ i ih =>
    rw [(expected_succ h i).1,(expected_succ h i).2,primitiveCount]
    simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
    omega

#print axioms expected_succ
#print axioms expected_sum
end KiwiLean.R420.Wall
