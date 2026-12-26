import KiwiLean.R405.TrianglePassport
import KiwiLean.R405.KleinInvariantIdentities
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
/-! # Verified numerical-degree interface for the explicit Klein covers -/
namespace KiwiLean.R405
open Set Function Polynomial PlatonicRead
open scoped OnePoint Polynomial
noncomputable section
namespace PlatonicRead
def from_degrees (P Q:ℂ[X]) (N d:ℕ) (hn:2≤N) (dp:P.natDegree=N)
    (dq:Q.natDegree=d) (qd:0<d) (lt:d<N)
    (nc:∀z:ℂ,P.eval z≠0 ∨ Q.eval z≠0) : GenuineRationalPair where
  n:=N
  degree_ge:=hn
  P:=P
  Q:=Q
  pd:=dp.le
  qd:=dq.le.trans lt.le
  qne:=fun h=>by rw [h,natDegree_zero] at dq;omega
  no_common:=nc
  top:=Or.inl (by
    rw [←dp,coeff_natDegree,leadingCoeff_ne_zero]
    intro h; rw [h,natDegree_zero] at dp;omega)
  nonconstant:=fun c eq=>by
    have e:=congrArg Polynomial.natDegree eq
    by_cases hz:c=0
    · simp [hz,dp] at e;omega
    · rw [natDegree_C_mul hz,dp,dq] at e;omega

theorem passport_from_three_forms (p:GenuineRationalPair) (a b c:ℕ)
    (ha:2≤a) (hb:2≤b) (hc:2≤c) (da:a∣p.n) (db:b∣p.n) (dc:c∣p.n)
    (size:(p.n:ℝ)*(1/(a:ℝ)+1/(b:ℝ)+1/(c:ℝ)-1)=2)
    (A B Z:ℂ[X]) (α β γ:ℂ) (az:α≠0) (bz:β≠0) (cz:γ≠0)
    (eA:p.P=C α*A^a) (eB:p.P-p.Q=C β*B^b) (eZ:p.Q=C γ*Z^c) :
    ∀x,p.e x=triWeight a b c (p.f x) :=by
  apply exact_triple_from_powers p a b c ha hb hc da db dc size
  intro w hw
  rcases hw with rfl|rfl|rfl
  · exact ⟨α,az,A,by simpa [fiberPolynomial,triWeight] using eA⟩
  · exact ⟨β,bz,B,by simpa [fiberPolynomial,triWeight] using eB⟩
  · exact ⟨γ,cz,Z,by simpa [fiberPolynomial,triWeight] using eZ⟩

theorem tetra_unshared (x:ℂ):tetA (x^2)≠0 ∨ 6*x*((x^2)^2+3)≠0 :=by
  by_contra! h
  obtain ⟨hz,t⟩:=h
  rcases mul_eq_zero.mp t with z|last'
  · have eq:x=0:=(mul_eq_zero.mp z).resolve_left (by norm_num)
    norm_num [eq,tetA] at hz
  · unfold tetA at hz
    have xo:x^2=1:=by linear_combination (hz-last')/6
    norm_num [xo] at last'

theorem octa_unshared (x:ℂ):octA (x^4)≠0 ∨ x*(x^4-1)≠0:=by
  by_contra! h
  obtain ⟨hz,t⟩:=h
  rcases mul_eq_zero.mp t with z|eq
  · norm_num [z,octA] at hz
  · norm_num [sub_eq_zero.mp eq,octA] at hz

theorem icosa_unshared (x:ℂ):icoH (x^5)≠0 ∨ x*icoF (x^5)≠0:=by
  by_contra! h
  obtain ⟨hz,t⟩:=h
  rcases mul_eq_zero.mp t with z|eq
  · norm_num [z,icoH] at hz
  · exact (icosa_nocommon (x^5)).elim (fun ne=>ne hz) (fun ne=>ne eq)
#print axioms passport_from_three_forms
#print axioms tetra_unshared
#print axioms octa_unshared
#print axioms icosa_unshared
end PlatonicRead
end
end KiwiLean.R405