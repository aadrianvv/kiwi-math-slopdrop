import TorsionPolynomial
namespace KiwiLean.P3a
open Polynomial ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

noncomputable def normalizedCyclotomic (n : ℕ) : ℤ[X] :=
  if n = 1 then 1-X else cyclotomic n ℤ

theorem normalizedCyclotomic_coeff_zero (n : ℕ) (hn : 0 < n) :
    (normalizedCyclotomic n).coeff 0 = 1 := by
  by_cases h : n = 1
  · simp [normalizedCyclotomic,h]
  · rw [normalizedCyclotomic,ite_eq_right h]
    exact cyclotomic_coeff_zero ℤ (by omega)

theorem normalizedCyclotomic_prod_divisors (n : ℕ) (hn : 0 < n) :
    ∏ j ∈ n.divisors, normalizedCyclotomic j = 1-X^n := by
  classical
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
  rw [← Finset.mul_prod_erase n.divisors normalizedCyclotomic h1]
  have hE : (∏ j ∈ n.divisors.erase 1, normalizedCyclotomic j) =
      ∏ j ∈ n.divisors.erase 1, cyclotomic j ℤ := by
    exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
  have he : (X-1 : ℤ[X]) * (∏ j ∈ n.divisors.erase 1, cyclotomic j ℤ) = X^n-1 := by
    rw [← cyclotomic_one ℤ]
    exact (Finset.mul_prod_erase n.divisors (fun j => cyclotomic j ℤ) h1).trans
      (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  rw [hE,normalizedCyclotomic,ite_eq_left rfl, show (1 - X : ℤ[X]) = -(X-1) by ring,
    neg_mul, he]
  ring

/-- Each normalized cyclotomic polynomial is an exact Euler product,
without residual signs. The n=1 convention makes every factor have
constant coefficient one. -/
theorem normalizedCyclotomic_euler (n : ℕ) (hn : 0 < n) :
    algebraMap ℤ[X] (RatFunc ℤ) (normalizedCyclotomic n) =
      ∏ i ∈ n.divisorsAntidiagonal,
        algebraMap ℤ[X] (RatFunc ℤ) (1-X^i.snd) ^ μ i.fst := by
  let f (n : ℕ) : RatFunc ℤ := algebraMap ℤ[X] _ (normalizedCyclotomic n)
  let g (n : ℕ) : RatFunc ℤ := algebraMap ℤ[X] _ (1-X^n)
  have hf (n : ℕ) (hn : 0 < n) : f n ≠ 0 := by
    change algebraMap ℤ[X] (RatFunc ℤ) (normalizedCyclotomic n) ≠ 0
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    intro h
    have H := normalizedCyclotomic_coeff_zero n hn
    rw [h, coeff_zero] at H
    exact zero_ne_one H
  have hg (n : ℕ) (hn : 0 < n) : g n ≠ 0 := by
    change algebraMap ℤ[X] (RatFunc ℤ) (1-X^n) ≠ 0
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    intro h
    have H := congrArg (fun p : ℤ[X] => p.coeff 0) h
    simp [coeff_X_pow,Ne.symm hn.ne'] at H
  have hprod (n : ℕ) (hn : 0 < n) : ∏ j ∈ n.divisors, f j = g n := by
    dsimp [f,g]
    rw [← map_prod, normalizedCyclotomic_prod_divisors n hn]
  exact ((prod_eq_iff_prod_pow_moebius_eq_of_nonzero hf hg).mp hprod n hn).symm

#print axioms normalizedCyclotomic_euler
end KiwiLean.P3a
