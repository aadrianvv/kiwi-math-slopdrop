module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dual.Basis

public section

/-!
# A graded determinant does not change on lifting a perfect fiber

The reduced determinant supplies one permutation of complementary
weights. Each other permutation has the same sum of weights.
It therefore either has a below-threshold entry, making its term
zero, or uses only entries exactly at the threshold, which are
constant. This is stronger than an invertibility statement on
an open neighborhood: the original determinant is a scalar unit.
-/

set_option autoImplicit false

namespace KiwiLean.R402.GradedDeterminantLift

open scoped BigOperators
open Function Module

noncomputable section

variable {K P ι : Type*} [Field K] [CommRing P] [Algebra K P]
variable [Fintype ι] [DecidableEq ι]

/-- An invertible reduced matrix with the graded weight pattern has
determinant exactly the scalar extension of its reduced determinant. -/
theorem det_eq_scalar_of_graded_pattern (ε : P →ₐ[K] K) (M : Matrix ι ι P)
    (weight : ι → ℕ) (d : ℕ)
    (below : ∀ i j, weight i + weight j < d → M i j = 0)
    (atDegree : ∀ i j, weight i + weight j = d → M i j = algebraMap K P (ε (M i j)))
    (above : ∀ i j, d < weight i + weight j → ε (M i j) = 0)
    (invertibleFiber : (M.map ε).det ≠ 0) :
    M.det = algebraMap K P ((M.map ε).det) := by
  classical
  let M₀ := M.map ε
  have someProduct : ∃ σ : Equiv.Perm ι, ∀ i, M₀ (σ i) i ≠ 0 := by
    by_contra! no
    apply invertibleFiber
    change M₀.det = 0
    rw [Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro σ _
    obtain ⟨i, hi⟩ := no σ
    have vanish : (∏ j, M₀ (σ j) j) = 0 :=
      Finset.prod_eq_zero (f := fun j => M₀ (σ j) j) (Finset.mem_univ i) hi
    rw [vanish, smul_zero]
  obtain ⟨π, matching⟩ := someProduct
  have exactWeights (i : ι) : weight (π i) + weight i = d := by
    by_contra ne
    apply matching i
    change ε (M (π i) i) = 0
    rcases lt_or_gt_of_ne ne with low | high
    · rw [below _ _ low, map_zero]
    · exact above _ _ high
  have sameSum (σ : Equiv.Perm ι) :
      (∑ i, (weight (σ i) + weight i)) = ∑ _ : ι, d := by
    calc
      (∑ i, (weight (σ i) + weight i)) = ∑ i, (weight (π i) + weight i) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          Equiv.sum_comp σ weight, Equiv.sum_comp π weight]
      _ = ∑ _ : ι, d := Finset.sum_congr rfl fun i _ => exactWeights i
  have mcomp : M.det = (M₀.map (algebraMap K P)).det := by
    rw [Matrix.det_apply, Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    by_cases noBelow : ∀ i, d ≤ weight (σ i) + weight i
    · apply Finset.prod_congr rfl
      intro i _
      have matchDegree : weight (σ i) + weight i = d := by
        apply le_antisymm _ (noBelow i)
        by_contra! tooLarge
        have larger : (∑ _ : ι, d) < ∑ j, (weight (σ j) + weight j) :=
          Finset.sum_lt_sum (fun j _ => noBelow j) ⟨i, Finset.mem_univ i, tooLarge⟩
        rw [sameSum] at larger
        exact (lt_irrefl _) larger
      exact atDegree _ _ matchDegree
    · push Not at noBelow
      obtain ⟨i, hi⟩ := noBelow
      have vanishes : M (σ i) i = 0 := below _ _ hi
      have vanishes' : M₀.map (algebraMap K P) (σ i) i = 0 := by
        change algebraMap K P (ε (M (σ i) i)) = 0
        rw [vanishes, map_zero, map_zero]
      have leftZero : (∏ j, M (σ j) j) = 0 :=
        Finset.prod_eq_zero (f := fun j => M (σ j) j) (Finset.mem_univ i) vanishes
      have rightZero : (∏ j, M₀.map (algebraMap K P) (σ j) j) = 0 :=
        Finset.prod_eq_zero (f := fun j => M₀.map (algebraMap K P) (σ j) j) (Finset.mem_univ i) vanishes'
      rw [leftZero, rightZero]
  exact mcomp.trans ((algebraMap K P).map_det M₀).symm

/-- The graded lifting criterion gives a unit, not just a nonzero
determinant over the parameter ring. -/
theorem det_isUnit_of_graded_pattern (ε : P →ₐ[K] K) (M : Matrix ι ι P)
    (weight : ι → ℕ) (d : ℕ)
    (below : ∀ i j, weight i + weight j < d → M i j = 0)
    (atDegree : ∀ i j, weight i + weight j = d → M i j = algebraMap K P (ε (M i j)))
    (above : ∀ i j, d < weight i + weight j → ε (M i j) = 0)
    (invertibleFiber : (M.map ε).det ≠ 0) : IsUnit M.det := by
  rw [det_eq_scalar_of_graded_pattern ε M weight d below atDegree above invertibleFiber]
  exact IsUnit.map (algebraMap K P) (isUnit_iff_ne_zero.mpr invertibleFiber)

end

end KiwiLean.R402.GradedDeterminantLift
