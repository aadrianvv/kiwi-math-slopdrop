import KiwiLean.R405.ActualSphericalComposition
import KiwiLean.R405.ExactQuotientPassport
/-! # A genuine homogeneous power equation forces all local divisibilities
Both the affine and reciprocal source charts are included. A finite polynomial
degree drop at infinity costs exactly its homogeneous deficit. -/
namespace KiwiLean.R405
open Set Function Polynomial
open scoped OnePoint Polynomial
noncomputable section
private theorem root_order_power (A:ℂ[X]) (h:A≠0) (k:ℕ) (z:ℂ) :
    (A^k).rootMultiplicity z=k*A.rootMultiplicity z :=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ h) h),ih,Nat.succ_mul]

theorem power_fibre_divides (p:GenuineRationalPair) (w:OnePoint ℂ) (k:ℕ)
    (div:k∣p.n) (a:ℂ) (na:a≠0) (A:ℂ[X]) (power:fiberPolynomial p.P p.Q w=C a*A^k)
    (x:OnePoint ℂ) (fx:p.f x=w) : k∣p.e x :=by
  let P:=fiberPolynomial p.P p.Q w
  have nz:P≠0:=fiberPolynomial_nonzero p.P p.Q w p.qne p.nonconstant
  have P0:C a*A^k≠0:=power ▸ nz
  have nzPow:A^k≠0:=right_ne_zero_of_mul P0
  cases x using OnePoint.rec with
  | coe x=>
    change k∣(fiberPolynomial p.P p.Q (p.f (x:OnePoint ℂ))).rootMultiplicity x
    rw [fx,power,rootMultiplicity_mul P0,rootMultiplicity_C,zero_add]
    by_cases zero:k=0
    · subst k;simp
    · have hA:A≠0:=fun eq=>nzPow (by rw [eq,zero_pow zero])
      rw [root_order_power A hA]
      exact dvd_mul_right _ _
  | infty=>
    change k∣(reflect p.n (fiberPolynomial p.P p.Q (p.f ∞))).rootMultiplicity 0
    rw [fx,reflect_origin_root_order p.n _ nz (fiberPolynomial_degree _ _ _ _ p.pd p.qd)]
    change k∣p.n-(fiberPolynomial p.P p.Q w).natDegree
    rw [power,natDegree_C_mul na,natDegree_pow]
    exact Nat.dvd_sub div (by simp)
#print axioms power_fibre_divides
end
end KiwiLean.R405