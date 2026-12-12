import P3aIntPolyCode
import Mathlib.Algebra.BigOperators.Fin

namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

namespace IntPolyCode

def finProd : (n : ℕ) → (Fin n → IntPolyCode) → IntPolyCode
  | 0, _ => mon 0 1
  | n+1, f => mul (f 0) (finProd n (fun i => f i.succ))

@[simp] theorem poly_finProd (n : ℕ) (f : Fin n → IntPolyCode) :
    (finProd n f).poly = ∏ i, (f i).poly := by
  induction n with
  | zero => simp [finProd,poly_mon]
  | succ n ih =>
    rw [finProd,poly_mul,ih,Fin.prod_univ_succ]

end IntPolyCode

/-- Executable check of the weighted polynomial identity for a presentation. -/
def onsetCrossCheck {d : ℕ} (w : Fin d → ℕ) (β : ℕ) (M K Q : IntPolyCode) : Bool :=
  let B := IntPolyCode.finProd d (fun i => IntPolyCode.expand (w i) (IntPolyCode.expand β M))
  let C := IntPolyCode.finProd d (fun i => IntPolyCode.expand (w i) (IntPolyCode.mul M K))
  let L := IntPolyCode.sub (IntPolyCode.mon 0 1) (IntPolyCode.mon β 1)
  let R := IntPolyCode.sub (IntPolyCode.mon 0 1) (IntPolyCode.mon 1 1)
  IntPolyCode.equal (IntPolyCode.mul (IntPolyCode.mul L Q) B)
    (IntPolyCode.mul (IntPolyCode.mul R (IntPolyCode.expand β Q)) C)

theorem onsetCrossCheck_correct {d β : ℕ} (w : Fin d → ℕ)
    (hw : ∀ i, 0 < w i) (hβ : 0 < β) (M K Q : IntPolyCode) :
    onsetCrossCheck w β M K Q = true ↔
      (1-Polynomial.X^β)*Q.poly*(∏ i,Polynomial.expand ℤ (w i) (Polynomial.expand ℤ β M.poly)) =
      (1-Polynomial.X)*Polynomial.expand ℤ β Q.poly*(∏ i,Polynomial.expand ℤ (w i) (M.poly*K.poly)) := by
  unfold onsetCrossCheck
  rw [IntPolyCode.equal_iff]
  simp only [IntPolyCode.poly_mul,IntPolyCode.poly_sub,IntPolyCode.poly_mon,
    Polynomial.monomial_one_right_eq_X_pow,pow_one,pow_zero,IntPolyCode.poly_finProd,
    IntPolyCode.poly_expand hβ,IntPolyCode.poly_expand (hw _)]

#print axioms onsetCrossCheck_correct
end KiwiLean.P3a
