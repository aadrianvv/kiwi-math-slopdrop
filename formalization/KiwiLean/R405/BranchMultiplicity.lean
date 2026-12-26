import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring

namespace KiwiLean.R405
open Polynomial
open scoped Polynomial
noncomputable section
variable {F : Type*} [Field F] [CharZero F]

/-- At a zero of a numerator with nonzero denominator the Wronskian has
exactly one less root multiplicity. This is the finite local-degree debit,
including higher-order ramification, not just a simple-root test. -/
theorem wronskian_root_order (U V : F[X]) (z : F)
    (hU : U ≠ 0) (hz : U.IsRoot z) (hV : V.eval z ≠ 0) :
    (U.derivative*V-U*V.derivative).rootMultiplicity z = U.rootMultiplicity z - 1 := by
  obtain ⟨A,hA,hndvd⟩ := U.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hU z
  let k := U.rootMultiplicity z
  have hk : 0 < k := (rootMultiplicity_pos hU).2 hz
  have hks : k-1+1=k := Nat.sub_add_cancel (Nat.one_le_of_lt hk)
  have ha : A.eval z ≠ 0 := by
    intro h
    exact hndvd (dvd_iff_isRoot.mpr h)
  let L : F[X] := X-C z
  let B : F[X] := C (k:F)*A*V + L*(A.derivative*V-A*V.derivative)
  have H : U.derivative*V-U*V.derivative = L^(k-1)*B := by
    have H0 : U = L^k*A := hA
    rw [H0,derivative_mul,show (L^k).derivative = C (k:F)*L^(k-1) by
      exact derivative_X_sub_C_pow z k]
    have H1 : L^k = L^(k-1)*L := by rw [←pow_succ,hks]
    rw [H1]
    unfold B
    ring
  have hB : B.eval z ≠ 0 := by
    unfold B L
    simp only [eval_add,eval_mul,eval_C,eval_sub,eval_X,sub_self,zero_mul,add_zero]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') ha) hV
  have hB0 : B ≠ 0 := fun h => hB (by rw [h,eval_zero])
  rw [H,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero z)) hB0)]
  change rootMultiplicity z ((X-C z : F[X]) ^ (k-1)) + B.rootMultiplicity z = k-1
  rw [rootMultiplicity_X_sub_C_pow,rootMultiplicity_eq_zero hB,add_zero]

omit [CharZero F] in
/-- Subtracting a finite target value times the denominator leaves the
Wronskian unchanged. -/
theorem relative_wronskian (P Q : F[X]) (c : F) :
    (P-C c*Q).derivative*Q-(P-C c*Q)*Q.derivative =
      P.derivative*Q-P*Q.derivative := by
  rw [derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add]
  ring

theorem finite_target_wronskian_order (P Q : F[X]) (z c : F)
    (hn : P-C c*Q ≠ 0) (hz : (P-C c*Q).IsRoot z) (hq : Q.eval z ≠ 0) :
    (P.derivative*Q-P*Q.derivative).rootMultiplicity z =
      (P-C c*Q).rootMultiplicity z-1 := by
  rw [←relative_wronskian P Q c]
  exact wronskian_root_order _ _ _ hn hz hq

/-- The infinity target uses the actual inverse target chart, whose
numerator is Q and denominator is P. The same debit follows. -/
theorem pole_wronskian_order (P Q : F[X]) (z : F)
    (hQ : Q ≠ 0) (hz : Q.IsRoot z) (hp : P.eval z ≠ 0) :
    (P.derivative*Q-P*Q.derivative).rootMultiplicity z = Q.rootMultiplicity z-1 := by
  have W := wronskian_root_order Q P z hQ hz hp
  have H : Q.derivative*P-Q*P.derivative = -(P.derivative*Q-P*Q.derivative) := by ring
  rw [H] at W
  let A := P.derivative*Q-P*Q.derivative
  change rootMultiplicity z (-A) = _ at W
  change rootMultiplicity z A = _
  by_cases hn : A = 0
  · simpa only [hn,neg_zero] using W
  · have Hneg : -A = C (-1:F)*A := by simp
    rw [Hneg,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr (by simp)) hn),rootMultiplicity_C,zero_add] at W
    exact W

#print axioms wronskian_root_order
#print axioms finite_target_wronskian_order
#print axioms pole_wronskian_order
end
end KiwiLean.R405
