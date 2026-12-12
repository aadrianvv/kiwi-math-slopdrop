import DivisorPolynomialProfile
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

/-- At a nonzero complex point, composing a polynomial with a positive
power preserves the order of the associated zero. -/
theorem rootMultiplicity_comp_X_pow (U : ℂ[X]) (hU : U ≠ 0)
    {k : ℕ} (hk : 0 < k) {y : ℂ} (hy : y ≠ 0) :
    (U.comp (X^k)).rootMultiplicity y = U.rootMultiplicity (y^k) := by
  have hn : U.comp (X^k) ≠ 0 := by
    intro he
    have H := congrArg natDegree he
    rw [natDegree_comp, natDegree_pow, natDegree_X, mul_one, natDegree_zero] at H
    rcases Nat.mul_eq_zero.mp H with h | h
    · have hC := eq_C_of_natDegree_eq_zero h
      rw [hC, C_comp, C_eq_zero] at he
      exact hU (by rw [hC,he,C_0])
    · exact hk.ne' h
  have hDeriv : deriv (fun z : ℂ => z ^ k) y ≠ 0 := by
    rw [deriv_pow_field]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (pow_ne_zero _ hy)
  have he := analyticOrderAt_comp_of_deriv_ne_zero
    (f:=fun z : ℂ => U.eval z) (z₀:=y) (g:=fun z : ℂ => z^k)
    (analyticAt_id.pow _) hDeriv
  have hp : (fun z : ℂ => (U.comp (X^k)).eval z) = (fun z => U.eval z) ∘ fun z => z^k := by
    funext z
    simp [eval_comp]
  rw [← hp, analyticOrderAt_eq_rootMultiplicity _ hn,
    analyticOrderAt_eq_rootMultiplicity _ hU] at he
  exact_mod_cast he

#print axioms rootMultiplicity_comp_X_pow
end KiwiLean.P3a
