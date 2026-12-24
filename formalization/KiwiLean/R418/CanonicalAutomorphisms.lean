import KiwiLean.R418.CanonicalOrbitTypes
import KiwiLean.R418.PointwisePermutationClosure

/-! The automorphisms of the true first-order orbit language are exactly the pointwise
closure of the group, for any degree. In particular a finite-agreement-closed group is
literally the full automorphism group of the structure to which the classification applies. -/
namespace KiwiLean.R418
open Finset FirstOrder FirstOrder.Language
open scoped FirstOrder
variable {α : Type*}

theorem closure_iff_canonical_automorphism (G : Subgroup (_root_.Equiv.Perm α)) (g : _root_.Equiv.Perm α) :
    g∈finiteAgreementClosure G ↔ ∃ e : α ≃[actionLanguage G] α, e.toEquiv=g := by
  classical
  constructor
  · intro approx
    have rel {n} (x : Fin n→α) : orbitName G (g ∘ x)=orbitName G x := by
      obtain ⟨h,hh,move⟩ := approx (univ.image x)
      exact (Quotient.sound (show MatchOrbit G ∅ x (g∘x) from
        ⟨h,hh,by simp,fun i=>move _ (mem_image_of_mem x (mem_univ i))⟩)).symm
    exact ⟨{ toEquiv := g
             map_fun' := by intro n f; exact nomatch f
             map_rel' := by intro n r x; change orbitName G (g∘x)=r ↔ orbitName G x=r; rw [rel] },rfl⟩
  · rintro ⟨e,rfl⟩ S
    let f := (Fintype.equivFin S).symm
    let x (i : Fin (Fintype.card S)) := (f i).val
    have h := e.map_rel' (orbitName G x) x
    change orbitName G (e∘x)=orbitName G x ↔ _ at h
    obtain ⟨g,hg,_,mx⟩ := Quotient.exact (h.mpr rfl).symm
    refine ⟨g,hg,fun z hz=>?_⟩
    have atz := mx (f.symm ⟨z,hz⟩)
    change g z=e z
    simpa only [x,Function.comp_apply,f.apply_symm_apply] using atz

#print axioms closure_iff_canonical_automorphism
end KiwiLean.R418
