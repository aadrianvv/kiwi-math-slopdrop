import DivisorPolynomial
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

theorem rootMultiplicity_prod_nonzero {I : Type*} (s : Finset I) (P : I → K[X])
    (hP : ∀ i ∈ s, P i ≠ 0) (y : K) :
    (∏ i ∈ s, P i).rootMultiplicity y = ∑ i ∈ s, (P i).rootMultiplicity y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
       Polynomial.rootMultiplicity_mul
         (mul_ne_zero (hP x (Finset.mem_insert_self _ _))
           (Finset.prod_ne_zero_iff.mpr (fun i hi => hP i (Finset.mem_insert_of_mem hi)))),
       ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))]

theorem rootMultiplicity_pow_nonzero (P : K[X]) (hP : P ≠ 0) (n : ℕ) (y : K) :
    (P ^ n).rootMultiplicity y = n * P.rootMultiplicity y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hP) hP), ih,
      Nat.succ_mul]

theorem normalized_linear_rootMultiplicity [DecidableEq K] {a : K} (ha : a ≠ 0) (y : K) :
    (1 - C a⁻¹ * X : K[X]).rootMultiplicity y = if y = a then 1 else 0 := by
  have he : (1 - C a⁻¹ * X : K[X]) = C (-a⁻¹) * (X - C a) := by
    rw [mul_sub, ← C_mul, neg_mul, inv_mul_cancel₀ ha, C_neg, C_neg, C_1, neg_mul]
    ring
  have hP : (C (-a⁻¹) * (X - C a) : K[X]) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero ha))) (X_sub_C_ne_zero a)
  rw [he, rootMultiplicity_mul hP, rootMultiplicity_C, zero_add, rootMultiplicity_X_sub_C]

theorem divisor_polynomial_profile (μ : K → ℕ) (hfinite : {a | μ a ≠ 0}.Finite)
    (hzero : μ 0 = 0) (y : K) :
    (∏ a ∈ hfinite.toFinset, (1 - C a⁻¹ * X : K[X])^μ a).rootMultiplicity y = μ y := by
  classical
  let S := hfinite.toFinset
  have hP (a : K) : (1 - C a⁻¹ * X : K[X]) ≠ 0 := by
    intro he
    have H := congrArg (fun P : K[X] => P.eval 0) he
    simp at H
  rw [rootMultiplicity_prod_nonzero S _ (fun i _ => pow_ne_zero _ (hP i))]
  have hf (a : K) (ha : a ∈ S) :
      ((1 - C a⁻¹ * X : K[X])^μ a).rootMultiplicity y = if a = y then μ y else 0 := by
    have hn : μ a ≠ 0 := hfinite.mem_toFinset.mp ha
    have ha0 : a ≠ 0 := fun h => hn (h ▸ hzero)
    rw [rootMultiplicity_pow_nonzero _ (hP a), normalized_linear_rootMultiplicity ha0]
    by_cases H : a = y
    · simp [H]
    · simp [H,Ne.symm H]
  rw [Finset.sum_congr rfl hf, Finset.sum_ite_eq']
  by_cases hy : y ∈ S
  · simp [hy]
  · have H : μ y = 0 := by
      by_contra ht
      exact hy (hfinite.mem_toFinset.mpr ht)
    simp [hy,H]

#print axioms divisor_polynomial_profile
end KiwiLean.P3a
