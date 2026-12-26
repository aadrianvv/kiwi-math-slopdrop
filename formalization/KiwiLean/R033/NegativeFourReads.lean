import KiwiLean.R033.FourCharts
import KiwiLean.R033.ShiftedKacRead
/-! An actual root-avoidance event, not an arbitrary family of signed observations.
For an even printed degree, one nonpositive polynomial on the whole real axis
bounds all four physical target readouts. A zero leading coefficient is
allowed; the physical tests never evaluate the reciprocal at zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem negative_reciprocal {n:ℕ}(hn:Even n)(v:ℕ→ℝ)
    (neg:∀x:ℝ,(kac (n+1) v).eval x≤0){x:ℝ}(nx:x≠0):
    (printedReverse n v).eval x≤0:=by
  have E:=reverse_eval n v (inv_ne_zero nx)
  rw [inv_inv] at E
  have hp:0<x⁻¹^n:=lt_of_le_of_ne (hn.pow_nonneg _) (Ne.symm (pow_ne_zero _ (inv_ne_zero nx)))
  exact nonpos_of_mul_nonpos_left (E.trans_le (neg x⁻¹)) hp

theorem all_negative_shifted_Kac {n:ℕ}(hn:Even n)(v:ℕ→ℝ)
    (neg:∀x:ℝ,(kac (n+1) v).eval x≤0)(rev sg:Bool)(t:ℝ):
    shiftedKacRead (n+1) (if rev then fun j=>v (n-j) else v) (if sg then -1 else 1) t≤0:=by
  let s:ℝ:=if sg then -1 else 1
  let x:=s*exp (-exp (-t))
  have sx:s≠0:=by cases sg <;>norm_num [s]
  have nx:x≠0:=mul_ne_zero sx (Real.exp_ne_zero _)
  rw [shiftedKacRead_actual]
  apply mul_nonpos_of_nonneg_of_nonpos (pulse_nonneg _ _)
  cases rev with
  | false=>exact neg x
  | true=>exact negative_reciprocal hn v neg nx
#print axioms all_negative_shifted_Kac
end KiwiLean.R033
