module

public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Polynomial
open scoped Classical BigOperators Polynomial

abbrev QuotientBi := Polynomial (Polynomial ℝ)

noncomputable def evalQuotientBi (x y : ℝ) : QuotientBi →+* ℝ :=
  (evalRingHom y).comp (mapRingHom (evalRingHom x))

theorem evalQuotientBi_ext {P Q : QuotientBi} (h : ∀ x y, evalQuotientBi x y P = evalQuotientBi x y Q) :
    P=Q := by
  ext j i
  have E (x : ℝ) : P.map (evalRingHom x) = Q.map (evalRingHom x) := by
    apply Polynomial.funext
    intro y
    exact h x y
  have H : P.coeff j=Q.coeff j := by
    apply Polynomial.funext
    intro x
    have K := congrArg (fun p : Polynomial ℝ=>p.coeff j) (E x)
    simp only [coeff_map] at K
    change evalRingHom x (P.coeff j) = evalRingHom x (Q.coeff j)
    exact K
  exact congrArg (fun p : Polynomial ℝ=>p.coeff i) H

noncomputable def coloredQuotientFactor (b : Bool) (z : ℝ) : QuotientBi :=
  if b then C (1+C z*X) else 1+C (C z)*X

@[simp] theorem evalQuotientBi_C_C (x y z : ℝ) : evalQuotientBi x y (C (C z)) = z := by
  simp [evalQuotientBi]

theorem evalQuotientBi_factor (x y z : ℝ) (b : Bool) :
    evalQuotientBi x y (coloredQuotientFactor b z) = 1+(if b then x else y)*z := by
  cases b <;> simp [evalQuotientBi,coloredQuotientFactor] <;> ring

theorem coloredQuotientFactor_monomial (b : Bool) (z : ℝ) :
    coloredQuotientFactor b z = if b then C (1+C z*X) else 1+C (C z)*X := rfl

#print axioms evalQuotientBi_ext
end KiwiLean.Speyer.Structure.Cells
