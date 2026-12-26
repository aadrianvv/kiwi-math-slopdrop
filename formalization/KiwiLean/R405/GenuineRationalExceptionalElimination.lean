import KiwiLean.R405.PhysicalExceptionalElimination
import KiwiLean.R405.SphericalTargetCoordinates
import KiwiLean.R405.ActualSphericalComposition

/-! # The exceptional orbit is eliminated for the genuine rational semiconjugacy
A local analytic section of the physical projection at each marked point suffices.
Neither a degree equality nor local-degree multiplicativity nor any assumed
classification of exceptional rational maps occurs among the hypotheses. -/
namespace KiwiLean.R405
open Set Filter Function Topology Polynomial Complex
open scoped OnePoint ComplexConjugate Polynomial
noncomputable section

theorem parameter_eq_source (x:OnePoint ℂ) : GenuineRationalPair.parameter x=sphereSource x := by
  cases x using OnePoint.rec <;> rfl

theorem original_projection_section_unramified (p:GenuineRationalPair) (x:OnePoint ℂ)
    {s:ℂ→OnePoint ℂ} (s0:s 0=x) (hol:SphericalAnalyticLift s)
    (inv:p.f ∘ s =ᶠ[𝓝 0] sphereSource (p.f x)) : p.e x=1 := by
  let u:=sphereRead x ∘ s
  have H:=genuine_sphere_target_read hol
  rw [s0] at H
  have uan:AnalyticAt ℂ u 0:=H.1
  have u0:u 0=0:=by simp [u,s0]
  have ut:Tendsto u (𝓝 0) (𝓝 0):=by simpa only [u0] using uan.continuousAt.tendsto
  have loc: p.localMap x ∘ u =ᶠ[𝓝 0] id := by
    have L:=(p.local_parameter_relation x).comp_tendsto ut
    filter_upwards [L,H.2,inv] with z l back iz
    apply sphereSource_injective (p.f x)
    change sphereSource (p.f x) (p.localMap x (u z))=sphereSource (p.f x) z
    change p.f (GenuineRationalPair.parameter x (u z))=
      GenuineRationalPair.parameter (p.f x) (p.localMap x (u z)) at l
    rw [parameter_eq_source,parameter_eq_source] at l
    change sphereSource x (u z)=s z at back
    rw [←l,back]
    exact iz
  have d:HasDerivAt (p.localMap x ∘ u) 1 0:=(hasDerivAt_id (0:ℂ)).congr_of_eventuallyEq loc
  have elim:(deriv (p.localMap x) 0)*(deriv u 0)=1:=by
    have d':HasDerivAt (p.localMap x ∘ u) ((deriv (p.localMap x) 0)*(deriv u 0)) 0 := by
      have hh:HasDerivAt (p.localMap x) (deriv (p.localMap x) 0) (u 0):=u0.symm ▸ (p.localMap_analytic x).differentiableAt.hasDerivAt
      exact hh.comp 0 uan.differentiableAt.hasDerivAt
    exact d'.unique d
  have ne:deriv (p.localMap x) 0≠0:=by intro he;simp [he] at elim
  have a:=(p.localMap_analytic x).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (p.localMap_zero x) ne
  rw [p.localMap_order] at a
  exact_mod_cast a

namespace GenuineRationalPair

def honestBranch (p:GenuineRationalPair):SphereBranchData p.f :=
  normalizedSphereBranchData p.n p.degree_ge p.P p.Q p.qne p.nonconstant p.pd p.qd p.no_common p.top

/-- All iterated backward orbits are infinite for the physical rational
semiconjugacy and its original unramified realoval section. Local degrees
are *derived from the map*, including at infinity and at poles. -/
theorem no_exceptional_orbit_of_oval_sections (f g h:GenuineRationalPair)
    (real:Function.Commute g.f (OnePoint.map (conj:ℂ→ℂ))) (line:InjOn g.f {x|OnePoint.map (conj:ℂ→ℂ) x=x})
    (inter:Semiconj h.f g.f f.f) (single:InjOn h.f {x|OnePoint.map (conj:ℂ→ℂ) x=x})
    (sections:∀x,OnePoint.map (conj:ℂ→ℂ) x=x→∃s:ℂ→OnePoint ℂ,s 0=x ∧ SphericalAnalyticLift s ∧
      h.f∘s=ᶠ[𝓝 0] sphereSource (h.f x)) :
    ∀z:OnePoint ℂ,{x|∃n:ℕ,(g.f^[n]) x=z}.Infinite := by
  apply semiconjugacy_all_backward_orbits_infinite g.n g.degree_ge g.P g.Q g.qne g.nonconstant
    g.pd g.qd g.no_common g.top real line f.f h.f f.honestBranch h.honestBranch inter
  · intro x
    have L:=local_degree_square h g f h x (funext inter)
    change g.e x*h.e (g.f x)=h.e x*f.e (h.f x)
    exact (Nat.mul_comm _ _).trans (L.trans (Nat.mul_comm _ _))
  · exact single
  · intro x hx
    obtain ⟨s,z,hol,inv⟩:=sections x hx
    exact original_projection_section_unramified h x z hol inv

#print axioms no_exceptional_orbit_of_oval_sections
end GenuineRationalPair
#print axioms original_projection_section_unramified
end
end KiwiLean.R405