import KiwiLean.R405.RealExceptionalFiber
import KiwiLean.R405.SemiconjugacyDegree
import KiwiLean.R405.ConjugateRamificationCollision
import KiwiLean.R405.ActualSphereBranchData

/-! # No exceptional backward orbit for the genuine projected semiconjugacy
The two conjugate full-ramification points would give an explicit collision
with infinity on the original real circle; one real exceptional point forces
an impossible full-degree fiber of the injective unramified projection. -/
namespace KiwiLean.R405
open Set Function Complex Polynomial
open scoped OnePoint ComplexConjugate Polynomial
noncomputable section
local notation "Jℂ" => OnePoint.map (conj : ℂ→ℂ)

theorem real_sphere_conjugation_involutive : Involutive Jℂ := by
  intro z
  cases z using OnePoint.rec with
  | infty=>rfl
  | coe a=>
    change ((conj (conj a):ℂ):OnePoint ℂ)=(a:OnePoint ℂ)
    rw [conj_conj]

theorem nonreal_exception_impossible (n:ℕ) (hn:2≤n) (P Q:ℂ[X]) (nq:Q≠0)
    (nonc:∀c:ℂ,P≠C c*Q) (pn:P.natDegree≤n) (qn:Q.natDegree≤n)
    (no:∀z:ℂ,P.eval z≠0 ∨ Q.eval z≠0) (top:P.coeff n≠0 ∨ Q.coeff n≠0)
    (real:Function.Commute (sphereRational n P Q) Jℂ)
    (line:InjOn (sphereRational n P Q) {x|Jℂ x=x}) (z:OnePoint ℂ)
    (nf:Jℂ z≠z) (e:z∈exceptionalSet (sphereRational n P Q)) : False := by
  let g:=sphereRational n P Q
  let G:=normalizedSphereBranchData n hn P Q nq nonc pn qn no top
  have full:= (genuine_exceptional_classification G).2.1
  cases z using OnePoint.rec with
  | infty=>exact nf rfl
  | coe a=>
    have na:conj a≠a:=fun h=>nf (congrArg ((↑):ℂ→OnePoint ℂ) h)
    have ea:G.e (a:OnePoint ℂ)=G.degree:=full _ e
    have ebar:G.e ((conj a:ℂ):OnePoint ℂ)=G.degree:=
      full _ (exceptional_under_involution Jℂ real_sphere_conjugation_involutive real e)
    have diff:g (a:OnePoint ℂ)≠g ((conj a:ℂ):OnePoint ℂ):=by
      intro he
      exact na (OnePoint.coe_injective (maximal_local_fiber G (a:OnePoint ℂ) ea he.symm))
    have mirror:g ((conj a:ℂ):OnePoint ℂ)=Jℂ (g (a:OnePoint ℂ)):=real (a:OnePoint ℂ)
    have finite:g (a:OnePoint ℂ)≠∞:=by intro he;exact diff (by rw [mirror,he];rfl)
    obtain ⟨u,eu⟩:∃u:ℂ,g (a:OnePoint ℂ)=(u:OnePoint ℂ):=by
      cases h:g (a:OnePoint ℂ) using OnePoint.rec with
      | infty=>exact False.elim (finite h)
      | coe u=>exact ⟨u,rfl⟩
    have ev:g ((conj a:ℂ):OnePoint ℂ)=((conj u:ℂ):OnePoint ℂ):=by rw [mirror,eu];rfl
    have nu:u≠conj u:=fun h=>diff (eu.trans ((congrArg ((↑):ℂ→OnePoint ℂ) h).trans ev.symm))
    change (fiberPolynomial P Q (g (a:OnePoint ℂ))).rootMultiplicity a=n at ea
    change (fiberPolynomial P Q (g ((conj a:ℂ):OnePoint ℂ))).rootMultiplicity (conj a)=n at ebar
    rw [eu] at ea
    rw [ev] at ebar
    obtain ⟨t,tR,coll⟩:=full_conjugate_fibers_collide n hn P Q pn qn nonc a u _ na nu ea ebar
    exact OnePoint.coe_ne_infty t (line (show Jℂ (t:OnePoint ℂ)=(t:OnePoint ℂ) from
      congrArg ((↑):ℂ→OnePoint ℂ) tR) (show Jℂ ∞=∞ from rfl) coll)

/-- The backward-orbit hypothesis needed for the greatest good weight,
earned for actual normalized rational maps in the hypotheses of §1. -/
theorem semiconjugacy_all_backward_orbits_infinite (n:ℕ) (hn:2≤n) (P Q:ℂ[X]) (nq:Q≠0)
    (nonc:∀c:ℂ,P≠C c*Q) (pn:P.natDegree≤n) (qn:Q.natDegree≤n)
    (no:∀z:ℂ,P.eval z≠0 ∨ Q.eval z≠0) (top:P.coeff n≠0 ∨ Q.coeff n≠0)
    (real:Function.Commute (sphereRational n P Q) Jℂ)
    (line:InjOn (sphereRational n P Q) {x|Jℂ x=x})
    (f h:OnePoint ℂ→OnePoint ℂ) (F:SphereBranchData f) (H:SphereBranchData h)
    (semi:Semiconj h (sphereRational n P Q) f)
    (product:∀x,sphereLocalOrder n P Q x*H.e (sphereRational n P Q x)=H.e x*F.e (h x))
    (inj:InjOn h {x|Jℂ x=x}) (unram:∀x,Jℂ x=x→H.e x=1) :
    ∀z:OnePoint ℂ,{x | ∃k:ℕ,((sphereRational n P Q)^[k]) x=z}.Infinite := by
  have deg:F.degree=n:=actual_semiconjugacy_degree_eq F (normalizedSphereBranchData n hn P Q nq nonc pn qn no top) H semi product
  exact full_back_infinite_unless_nonreal_pair (normalizedSphereBranchData n hn P Q nq nonc pn qn no top)
    F H deg semi product Jℂ real_sphere_conjugation_involutive real inj unram
    (nonreal_exception_impossible n hn P Q nq nonc pn qn no top real line)

#print axioms nonreal_exception_impossible
#print axioms semiconjugacy_all_backward_orbits_infinite
end
end KiwiLean.R405
