import KiwiLean.R405.RationalSphereCharts
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-! # The real degree hypothesis rules out an identity iterate on any open set
This is the algebraic part: a degree ≥ 2 rational sphere map is not injective.
No degree-multiplication theorem about iterated rational presentations, generic
ramification assumptions, or separability certificate is needed.
-/
namespace KiwiLean.R405
open Set Function Polynomial
open scoped OnePoint Polynomial
noncomputable section

/-- An injective complex polynomial has degree at most one. Reading the
single fiber above P(0) forces a pure power plus a constant. The primitive
root of unity then rules out every degree at least two at once. -/
theorem injective_polynomial_degree (P:ℂ[X]) (inj:Injective P.eval) : P.natDegree≤1 := by
  by_contra! h
  let R:=P-C (P.eval 0)
  have d:R.natDegree=P.natDegree := natDegree_sub_C
  have rroot : ∀u∈R.roots,u=0 := by
    intro u hu
    apply inj
    have H:=Polynomial.isRoot_of_mem_roots hu
    change (P-C (P.eval 0)).eval u=0 at H
    simpa only [eval_sub,eval_C,sub_eq_zero] using H
  have rr : R.roots=Multiset.replicate R.natDegree 0 := by
    rw [←IsAlgClosed.card_roots_eq_natDegree (p:=R)]
    exact Multiset.eq_replicate_card.mpr rroot
  have mon : C R.leadingCoeff * X^R.natDegree=R := by
    simpa only [rr,Multiset.map_replicate,map_zero,sub_zero,Multiset.prod_replicate] using
      C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p:=R))
  have evalR (z:ℂ) : R.eval z=R.leadingCoeff*z^R.natDegree := by
    have H:=congrArg (fun q:ℂ[X] => q.eval z) mon
    simpa only [eval_mul,eval_C,eval_pow,eval_X] using H.symm
  have hn : 1<R.natDegree := d ▸ h
  let ζ:ℂ:=Complex.exp (2*Real.pi*Complex.I/R.natDegree)
  have prim : IsPrimitiveRoot ζ R.natDegree := Complex.isPrimitiveRoot_exp _ (by omega)
  apply prim.ne_one hn
  apply inj
  have E:R.eval ζ=R.eval 1 := by rw [evalR,evalR,prim.pow_eq_one,one_pow]
  simpa only [R,eval_sub,eval_C,sub_left_inj] using E

private theorem constant_of_no_finite_zero (P:ℂ[X]) (h:∀z:ℂ,P.eval z≠0) : P=C (P.coeff 0) :=
  IsAlgClosed.roots_eq_zero_iff.mp (Multiset.eq_zero_of_forall_notMem fun z hz => h z (Polynomial.isRoot_of_mem_roots hz))

/-- If the finite sphere-valued map is injective, its numerator or its
denominator gives an injective polynomial, according to where infinity goes.
A reduced pair is encoded by the genuine absence of a common zero. -/
theorem rational_degree_two_not_injective (n:ℕ) (P Q:ℂ[X]) (hn:2≤n)
    (htop:P.coeff n≠0 ∨ Q.coeff n≠0) (hno:∀z:ℂ,P.eval z≠0 ∨ Q.eval z≠0) :
    ¬Injective (sphereRational n P Q) := by
  intro hi
  have distinguish (z:ℂ) : sphereRational n P Q ↑z≠sphereRational n P Q ∞ :=
    fun h => OnePoint.coe_ne_infty z (hi h)
  have id' (x y:ℂ) (hP:P.eval x=P.eval y) (hQ:Q.eval x=Q.eval y) : x=y := by
    apply OnePoint.coe_injective
    apply hi
    change projectiveValue (P.eval x) (Q.eval x)=projectiveValue (P.eval y) (Q.eval y)
    rw [hP,hQ]
  by_cases q:Q.coeff n=0
  · have noQ (z:ℂ) : Q.eval z≠0 := by
      intro hz
      apply distinguish z
      change projectiveValue (P.eval z) (Q.eval z)=projectiveValue (P.coeff n) (Q.coeff n)
      simp [projectiveValue,q,hz]
    have cq:=constant_of_no_finite_zero Q noQ
    have inj : Injective P.eval := fun {x y} h => id' x y h (by rw [cq];simp)
    have nd:=le_natDegree_of_ne_zero (htop.resolve_right (not_not.mpr q))
    have low:=injective_polynomial_degree P inj
    omega
  · let c:=P.coeff n/Q.coeff n
    let R:=P-C c*Q
    have noR(z:ℂ): R.eval z≠0 := by
      intro hr
      have E : P.eval z=c*Q.eval z := sub_eq_zero.mp (by simpa only [R,eval_sub,eval_mul,eval_C] using hr)
      have qz:Q.eval z≠0 := by
        intro h
        have hp0:P.eval z=0 := E.trans (by rw [h,mul_zero])
        exact (hno z).elim (· hp0) (· h)
      apply distinguish z
      change projectiveValue (P.eval z) (Q.eval z)=projectiveValue (P.coeff n) (Q.coeff n)
      simp only [projectiveValue,ite_eq_right qz,ite_eq_right q]
      exact congrArg (some:ℂ→OnePoint ℂ) ((div_eq_iff qz).mpr E)
    have cr:=constant_of_no_finite_zero R noR
    have same (x:ℂ) : P.eval x-c*Q.eval x=R.coeff 0 := by
      have H:=congrArg (fun T:ℂ[X] => T.eval x) cr
      simpa only [R,eval_sub,eval_mul,eval_C] using H
    have inj : Injective Q.eval := by
      intro x y he
      apply id' x y _ he
      simpa only [he,sub_left_inj] using (same x).trans (same y).symm
    have nd:=le_natDegree_of_ne_zero q
    have low:=injective_polynomial_degree Q inj
    omega

#print axioms rational_degree_two_not_injective
end
end KiwiLean.R405
