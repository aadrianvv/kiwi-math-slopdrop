import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

/-! If the h-vector changes by a single interval of ones, its lower primitive
dimensions change in precisely the first degree of that interval. The inertia
change in the middle degree is determined by parity. -/
namespace KiwiLean.R420.Wall
open scoped BigOperators
set_option autoImplicit false

def primitiveCount (h : ℕ → ℤ) (j : ℕ) : ℤ :=
  h j - if j=0 then 0 else h (j-1)

def expectedPositive (h : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (i+1), if (i-j)%2=0 then primitiveCount h j else 0

def expectedNegative (h : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (i+1), if (i-j)%2=1 then primitiveCount h j else 0

theorem primitive_step {h g : ℕ → ℤ} {i a : ℕ}
    (step : ∀ j ≤ i, g j = h j + if a ≤ j then 1 else 0)
    (j : ℕ) (hj : j≤i) :
    primitiveCount g j = primitiveCount h j + if j=a then 1 else 0 := by
  unfold primitiveCount
  rw [step j hj]
  by_cases z : j=0
  · subst j
    by_cases za : a=0
    · simp [za]
    · have hp : ¬ a≤0 := by omega
      simp [hp,Ne.symm za]
  rw [ite_eq_right z,ite_eq_right z,step (j-1) (by omega)]
  by_cases e : j=a
  · have l : a≤j := by omega
    have nl : ¬a≤j-1 := by omega
    rw [ite_eq_left l,ite_eq_right nl,ite_eq_left e]
    omega
  · by_cases l : a≤j
    · have l' : a≤j-1 := by omega
      simp [l,l',e]
    · have nl' : ¬ a≤j-1 := by omega
      simp [l,nl',e]

theorem expected_change {h g : ℕ → ℤ} {i a : ℕ} (ha : a≤i)
    (step : ∀ j ≤ i, g j = h j + if a ≤ j then 1 else 0) :
    expectedPositive g i = expectedPositive h i + (if (i-a)%2=0 then 1 else 0) ∧
    expectedNegative g i = expectedNegative h i + (if (i-a)%2=1 then 1 else 0) := by
  have count (p : ℕ) :
      ∑ j ∈ Finset.range (i+1), (if (i-j)%2=p then primitiveCount g j else 0) =
      (∑ j ∈ Finset.range (i+1), (if (i-j)%2=p then primitiveCount h j else 0)) +
      (if (i-a)%2=p then 1 else 0) := by
    calc
      _ = ∑ j ∈ Finset.range (i+1),
          ((if (i-j)%2=p then primitiveCount h j else 0) +
           (if j=a ∧ (i-a)%2=p then (1:ℤ) else 0)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have le : j≤i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [primitive_step step j le]
        by_cases e : j=a
        · subst j
          by_cases b : (i-a)%2=p <;> simp [b]
        · by_cases b : (i-j)%2=p <;> simp [b,e]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        by_cases b : (i-a)%2=p
        · simp only [b, and_true, ite_true]
          rw [Finset.sum_eq_single a]
          · simp
          · intro j _ ne
            simp [ne]
          · intro hn
            exact (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))).elim
        · simp [b]
  exact ⟨count 0,count 1⟩

#print axioms expected_change
end KiwiLean.R420.Wall
