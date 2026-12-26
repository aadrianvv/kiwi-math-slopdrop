import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring

namespace KiwiLean.R405
open Polynomial Filter
open scoped Polynomial Topology
noncomputable section

variable {F : Type*} [NontriviallyNormedField F]

private theorem eval_analytic (P : F[X]) (z : F) :
    AnalyticAt F (fun x => P.eval x) z := by
  simpa [Polynomial.aeval_def] using (analyticAt_id.aeval_polynomial P : AnalyticAt F (fun x : F => aeval x P) z)

/-- The literal local analytic order equals the algebraic numerator root
multiplicity when the denominator is a unit at the original point. -/
theorem analytic_ratio_root_order (P Q : F[X]) (z : F)
    (hP : P≠0) (hQ : Q.eval z≠0) :
    analyticOrderAt (fun x => P.eval x/Q.eval x) z = (P.rootMultiplicity z:ℕ∞) := by
  obtain ⟨A,hA,hndvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP z
  have ha : A.eval z≠0 := by
    intro h
    exact hndvd (dvd_iff_isRoot.mpr h)
  have han := (eval_analytic A z).fun_div (eval_analytic Q z) hQ
  have hp := (eval_analytic P z).fun_div (eval_analytic Q z) hQ
  apply hp.analyticOrderAt_eq_natCast.mpr
  refine ⟨fun x => A.eval x/Q.eval x,han,div_ne_zero ha hQ,?_⟩
  apply Eventually.of_forall
  intro x
  conv_lhs => rw [hA]
  simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C,smul_eq_mul]
  rw [mul_div_assoc]

/-- At a finite target value read in the actual affine chart, the genuine
analytic local order is the multiplicity of P−cQ, not a surrogate. -/
theorem analytic_finite_target_order (P Q : F[X]) (z c : F)
    (hP : P-C c*Q≠0) (hQ : Q.eval z≠0) :
    analyticOrderAt (fun x => P.eval x/Q.eval x-c) z =
      ((P-C c*Q).rootMultiplicity z:ℕ∞) := by
  have H := analytic_ratio_root_order (P-C c*Q) Q z hP hQ
  have he : (fun x => P.eval x/Q.eval x-c) =ᶠ[𝓝 z] (fun x => (P-C c*Q).eval x/Q.eval x) := by
    filter_upwards [(eval_analytic Q z).continuousAt.eventually_ne hQ] with x hx
    simp only [eval_sub,eval_mul,eval_C,sub_div]
    rw [mul_div_assoc,div_self hx,mul_one]
  rw [analyticOrderAt_congr he,H]

#print axioms analytic_ratio_root_order
#print axioms analytic_finite_target_order
end
end KiwiLean.R405
