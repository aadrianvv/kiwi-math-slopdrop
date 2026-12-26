import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

namespace KiwiLean.R405
open Polynomial
open scoped Polynomial
noncomputable section
variable {F : Type*} [Field F]

def polarEuler (n : ℕ) (P : F[X]) : F[X] :=
  C (n:F)*P-X*P.derivative

theorem polarEuler_coeff (n i : ℕ) (P : F[X]) :
    (polarEuler n P).coeff i = ((n:F)-(i:F))*P.coeff i := by
  cases i with
  | zero => simp [polarEuler]
  | succ i =>
    simp only [polarEuler,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_derivative,
      Nat.cast_succ]
    ring

theorem polarEuler_degree {n : ℕ} (hn : 1 ≤ n) (P : F[X]) (hP : P.natDegree ≤ n) :
    (polarEuler n P).natDegree ≤ n-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [polarEuler_coeff]
  by_cases h : i=n
  · subst i; simp
  · have H : n<i := by omega
    rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt H),mul_zero]

/-- Differentiating homogeneous reciprocals gives the actual polar derivative,
including all vanishing leading coefficients. -/
theorem derivative_reflect (n : ℕ) (hn : 1 ≤ n) (P : F[X]) (hP : P.natDegree ≤ n) :
    (reflect n P).derivative = reflect (n-1) (polarEuler n P) := by
  ext i
  rw [coeff_derivative,coeff_reflect,coeff_reflect,polarEuler_coeff]
  by_cases hi : i+1≤n
  · rw [revAt_le hi,revAt_le (show i≤n-1 by omega)]
    have H : n-(i+1)=n-1-i := by omega
    rw [H]
    have hcast : ((n:F)-((n-1-i:ℕ):F)) = ((i+1:ℕ):F) := by
      have E : n=(i+1)+(n-1-i) := by omega
      exact sub_eq_iff_eq_add.mpr (by simpa only [Nat.cast_add] using congrArg (fun a : ℕ => (a:F)) E)
    rw [hcast]
    simp only [Nat.cast_add,Nat.cast_one]
    ring
  · have hi' : n<i+1 := by omega
    have hi'' : n-1<i := by omega
    rw [revAt_eq_self_of_lt hi',revAt_eq_self_of_lt hi'']
    rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt hi'),zero_mul]
    by_cases h : i=n
    · subst i; simp
    · have H : n<i := by omega
      rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt H),mul_zero]

/-- The worst degree 2n−1 terms cancel, including the case of two full-degree
coprime polynomials. -/
theorem wronskian_degree_bound (n : ℕ) (hn : 1≤n) (P Q : F[X])
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n) :
    (P.derivative*Q-P*Q.derivative).natDegree ≤ 2*n-2 := by
  have hp := (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)
  have hq := (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right hQ 1)
  have hpd : (P.derivative*Q).natDegree ≤ (n-1)+n :=
    (natDegree_mul_le).trans (Nat.add_le_add hp hQ)
  have hqd : (P*Q.derivative).natDegree ≤ n+(n-1) :=
    (natDegree_mul_le).trans (Nat.add_le_add hP hq)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub]
  by_cases he : i=2*n-1
  · have E1 : i=(n-1)+n := by omega
    have E2 : i=n+(n-1) := by omega
    rw [show (P.derivative*Q).coeff i = P.derivative.coeff (n-1)*Q.coeff n by
      rw [E1,coeff_mul_add_eq_of_natDegree_le hp hQ],
      show (P*Q.derivative).coeff i = P.coeff n*Q.derivative.coeff (n-1) by
      rw [E2,coeff_mul_add_eq_of_natDegree_le hP hq]]
    rw [coeff_derivative,coeff_derivative,show n-1+1=n by omega]
    ring
  · have h1 : (n-1)+n<i := by omega
    have h2 : n+(n-1)<i := by omega
    rw [coeff_eq_zero_of_natDegree_lt (hpd.trans_lt h1),
      coeff_eq_zero_of_natDegree_lt (hqd.trans_lt h2),sub_self]

/-- The reciprocal-coordinate Wronskian is the exact reflected Wronskian
of homogeneous degree 2n−2, up to orientation sign. -/
theorem reciprocal_wronskian (n : ℕ) (hn : 1≤n) (P Q : F[X])
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n) :
    (reflect n P).derivative*reflect n Q-reflect n P*(reflect n Q).derivative =
      -reflect (2*n-2) (P.derivative*Q-P*Q.derivative) := by
  rw [derivative_reflect n hn P hP,derivative_reflect n hn Q hQ,
    ← reflect_mul _ _ (polarEuler_degree hn P hP) hQ,
    ← reflect_mul _ _ hP (polarEuler_degree hn Q hQ),
    show n+(n-1)=(n-1)+n by omega,← reflect_sub]
  have E : polarEuler n P*Q-P*polarEuler n Q =
      -(X*(P.derivative*Q-P*Q.derivative)) := by unfold polarEuler; ring
  rw [E,reflect_neg,show (n-1)+n=1+(2*n-2) by omega,
    reflect_mul _ _ (show (X:F[X]).natDegree≤1 by simp)
      (wronskian_degree_bound n hn P Q hP hQ),reflect_one_X,one_mul]

#print axioms derivative_reflect
#print axioms wronskian_degree_bound
#print axioms reciprocal_wronskian
end
end KiwiLean.R405
