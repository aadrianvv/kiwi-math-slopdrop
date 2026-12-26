import KiwiLean.R405.PolarPolynomial
import KiwiLean.R405.RationalSphereCharts
import Mathlib.RingTheory.EuclideanDomain

/-! # A meromorphic primitive-surface coordinate in a spherical chart is rational
A finite list of *actual* affine poles supplies their clearing factors. The
reciprocal germ and polynomial reflection then give an exact polynomial
numerator by Liouville, with the original meromorphic function valid at every
ordinary point, not just as a formal Taylor identity. -/
namespace KiwiLean.R405
open Set Filter Function Topology Polynomial
open scoped OnePoint Polynomial
noncomputable section

/-- Clear all finite poles at once; no chosen Laurent coefficient is needed. -/
theorem clear_physical_poles (f:ℂ→ℂ) (E:Finset ℂ) (hm:∀z,MeromorphicAt f z)
    (an:∀z:ℂ,z∉E → AnalyticAt ℂ f z) :
    ∃Q:ℂ[X],Q≠0 ∧ (∀z:ℂ,z∉E → Q.eval z≠0) ∧ Differentiable ℂ (fun z=>Q.eval z*f z) := by
  classical
  choose k hk using hm
  let L(z:ℂ):ℂ[X]:=(X-C z)^k z
  let Q:=∏z∈E,L z
  have coeff (z:ℂ):L z≠0:=pow_ne_zero _ (X_sub_C_ne_zero _)
  have evaluate (z t:ℂ):(L z).eval t=(t-z)^k z:=by simp [L]
  refine ⟨Q,Finset.prod_ne_zero_iff.mpr (fun z _=>coeff z),?_,?_⟩
  · intro z hz
    unfold Q;rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun w hw=>evaluate w z ▸ pow_ne_zero _ (sub_ne_zero.mpr (fun e=>hz (e.symm ▸ hw))))
  · intro z
    by_cases hz:z∈E
    · let A:=∏w∈E.erase z,L w
      have prod:A*L z=Q:=E.prod_erase_mul L hz
      have al:AnalyticAt ℂ (fun t:ℂ=>A.eval t) z:=analyticAt_id.aeval_polynomial A
      have hterm:AnalyticAt ℂ (fun t:ℂ=>(t-z)^k z*f t) z:=by simpa only [smul_eq_mul] using hk z
      apply (al.fun_mul hterm).differentiableAt.congr_of_eventuallyEq
      filter_upwards with t
      rw [←prod,eval_mul,evaluate,mul_assoc]
    · exact ((analyticAt_id.aeval_polynomial Q).fun_mul (an z hz)).differentiableAt

/-- Exact unreduced pair. In particular its denominator is nonzero off the
specified physical poles, and the original ordinary read agrees there. -/
theorem sphere_meromorphic_rational_pair (f:ℂ→ℂ) (E:Finset ℂ) (hm:∀z,MeromorphicAt f z)
    (an:∀z:ℂ,z∉E → AnalyticAt ℂ f z) (endMer:MeromorphicAt (fun t:ℂ=>f t⁻¹) 0) :
    ∃P Q:ℂ[X],Q≠0 ∧ (∀z:ℂ,z∉E → Q.eval z≠0) ∧ ∀z:ℂ,Q.eval z*f z=P.eval z := by
  obtain ⟨Q,nq,safe,hQ⟩:=clear_physical_poles f E hm an
  obtain ⟨k,ak⟩:=endMer
  let m:=Q.natDegree
  let F:=fun z:ℂ=>Q.eval z*f z
  let G:=fun t:ℂ=>(reflect m Q).eval t*(t^k*f t⁻¹)
  have ap:AnalyticAt ℂ (fun t:ℂ=>(reflect m Q).eval t) 0:=analyticAt_id.aeval_polynomial _
  have ea:AnalyticAt ℂ G 0:=ap.fun_mul (by simpa only [sub_zero,smul_eq_mul] using ak)
  have eq:∀ᶠ t in 𝓝[≠] (0:ℂ),G t=t^(k+m)*F t⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [G,F]
    rw [reflected_eval Q le_rfl (show t≠0 from ht),pow_add]
    ring
  obtain ⟨P,_,hp⟩:=polynomial_of_polar_end (k+m) hQ ea eq
  exact ⟨P,Q,nq,safe,hp⟩

/-- Remove common factors seriously: the denominator is nonzero, the two
polynomials are coprime, and away from the original finite pole set their
quotient is exactly the original scalar. -/
theorem sphere_meromorphic_reduced_pair (f:ℂ→ℂ) (E:Finset ℂ) (hm:∀z,MeromorphicAt f z)
    (an:∀z:ℂ,z∉E → AnalyticAt ℂ f z) (endMer:MeromorphicAt (fun t:ℂ=>f t⁻¹) 0) :
    ∃A B:ℂ[X],B≠0 ∧ IsCoprime A B ∧ ∀z:ℂ,z∉E → B.eval z≠0 ∧ f z=A.eval z/B.eval z := by
  obtain ⟨P,Q,nq,safe,eq⟩:=sphere_meromorphic_rational_pair f E hm an endMer
  let L:=GCDMonoid.gcd P Q
  let A:=P/L
  let B:=Q/L
  have nz:L≠0:=gcd_ne_zero_of_right nq
  have p:L*A=P:=EuclideanDomain.mul_div_cancel' nz (gcd_dvd_left _ _)
  have q:L*B=Q:=EuclideanDomain.mul_div_cancel' nz (gcd_dvd_right _ _)
  refine ⟨A,B,right_div_gcd_ne_zero nq,isCoprime_div_gcd_div_gcd nq,?_⟩
  intro z hz
  have e:=eq z
  have nf:=safe z hz
  rw [←q,eval_mul] at nf e
  rw [←p,eval_mul] at e
  obtain ⟨nl,nb⟩:=mul_ne_zero_iff.mp nf
  refine ⟨nb,(eq_div_iff nb).mpr ?_⟩
  exact (mul_left_cancel₀ nl (show L.eval z*(f z*B.eval z)=L.eval z*A.eval z from by simpa only [mul_assoc,mul_comm (f z) (B.eval z)] using e))

#print axioms clear_physical_poles
#print axioms sphere_meromorphic_rational_pair
#print axioms sphere_meromorphic_reduced_pair
end
end KiwiLean.R405
