import RayPolynomialSummation
import Mathlib.Algebra.MvPolynomial.Equiv

namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

noncomputable def rayParametricSum {σ : Type*}
    (P : Polynomial (MvPolynomial σ ℚ)) (lo hi : MvPolynomial σ ℚ) : MvPolynomial σ ℚ :=
  (polyAntidiff P).eval (hi+1) - (polyAntidiff P).eval lo

theorem polyAntidiff_map_eval {σ : Type*} (P : Polynomial (MvPolynomial σ ℚ))
    (v : σ→ℚ) (z : ℚ) :
    (polyAntidiff (P.map (MvPolynomial.eval v))).eval z =
      ((polyAntidiff P).map (MvPolynomial.eval v)).eval z := by
  classical
  rw [polyAntidiff,polyAntidiff,Polynomial.map_sum,eval_finsetSum,eval_finsetSum]
  have H : (P.map (MvPolynomial.eval v)).support ⊆ P.support := support_map_subset _ _
  rw [←Finset.sum_subset H]
  · apply Finset.sum_congr rfl
    intro i hi
    have he : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id ℚ := by ext a; simp
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map]
    simp [he]
  · intro i hi Hn
    have H' : (P.map (MvPolynomial.eval v)).coeff i=0 := by
      by_contra ht
      exact Hn (mem_support_iff.mpr ht)
    rw [Polynomial.coeff_map] at H'
    rw [Polynomial.map_mul,Polynomial.map_C]
    simp [H']

theorem ray_parametric_polynomial_summation {σ : Type*}
    (P : Polynomial (MvPolynomial σ ℚ)) (lo hi : MvPolynomial σ ℚ) (v : σ→ℚ)
    (a b : ℤ) (ha : MvPolynomial.eval v lo=(a:ℚ))
    (hb : MvPolynomial.eval v hi=(b:ℚ)) (hab : a≤b+1) :
    (∑ k∈Finset.Icc a b,(P.map (MvPolynomial.eval v)).eval (k:ℚ)) =
      MvPolynomial.eval v (rayParametricSum P lo hi) := by
  rw [polynomial_sum_int_interval _ _ _ hab,rayParametricSum,map_sub]
  rw [polyAntidiff_map_eval,polyAntidiff_map_eval]
  rw [←Polynomial.eval₂_at_apply,←Polynomial.eval₂_at_apply]
  simp only [eval_map,map_add,map_one,ha,hb,Int.cast_add,Int.cast_one]

#print axioms ray_parametric_polynomial_summation
end KiwiLean.P3a
