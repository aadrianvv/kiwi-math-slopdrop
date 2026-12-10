module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

open Polynomial
open scoped Polynomial
namespace KiwiLean.Speyer

/-- Inserting a Chern root changes an ordinary elementary coefficient
by the adjoining root times the previous elementary coefficient. -/
theorem append_chern_root {R : Type*} [CommRing R] (p : R[X]) (u : R) (j : ℕ) :
    ((1 + C u * X)*p).coeff j = p.coeff j +
      if j = 0 then 0 else u * p.coeff (j-1) := by
  cases j with
  | zero => rw [add_mul,one_mul,coeff_add,mul_assoc,coeff_C_mul,coeff_X_mul_zero,ite_eq_left rfl,mul_zero]
  | succ j =>
    rw [add_mul,one_mul,coeff_add,mul_assoc,coeff_C_mul,coeff_X_mul,Nat.add_sub_cancel,ite_eq_right (Nat.succ_ne_zero _)]

/-- The mixed deletion--contraction subtraction is pointwise algebra.
The intersection operators enter here through the common old fan
weights and the additional quotient root u. -/
theorem mixed_degree_identity {F : Type*} [Fintype F]
    (W u c cprev q qprev : F → ℝ) :
    let gM := ∑ x, W x * (c x * (q x + u x * qprev x))
    let gD := ∑ x, W x * ((c x - u x*cprev x) * q x)
    let gK := ∑ x, (W x*u x) * (cprev x * (q x+u x*qprev x))
    gM-gD-gK = ∑ x, (W x*u x)*((c x-u x*cprev x)*qprev x) := by
  dsimp only
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem quadratic_from_effective_mixed_degree {F : Type*} [Fintype F]
    (W u c cprev q : F → ℝ)
    (heff : 0 ≤ ∑ x, (W x*u x)*(c x-u x*cprev x)) :
    let gM := ∑ x, W x * (c x * (q x + u x))
    let gD := ∑ x, W x * ((c x - u x*cprev x) * q x)
    let gK := ∑ x, (W x*u x) * (cprev x * (q x+u x))
    gD+gK ≤ gM := by
  have H := mixed_degree_identity W u c cprev q (fun _ => 1)
  dsimp only at H ⊢
  simp only [mul_one] at H
  linarith

#print axioms mixed_degree_identity
#print axioms quadratic_from_effective_mixed_degree
end KiwiLean.Speyer
