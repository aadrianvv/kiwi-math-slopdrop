import Mathlib.Algebra.Module.NatInt
import OAI.RepresentationTheory.Saxl.CyclicSector
/-! Genuine finite-group semisimple lifting from a subrepresentation of an image. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl

theorem subrange_support {G X Y Z : Type*} [Group G] [Finite G] [AddCommMonoid X] [Module ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] [AddCommMonoid Z] [Module ℂ Z]
    (ρ : Representation ℂ G X) (σ : Representation ℂ G Y) (τ : Representation ℂ G Z)
    (S : Subrepresentation ρ) (M : Representation.IntertwiningMap S.toRepresentation σ)
    (U : Subrepresentation σ) (hU : U ≤ M.range)
    (f : Representation.IntertwiningMap τ U.toRepresentation) (hf : f ≠ 0) :
    ∃ g : Representation.IntertwiningMap τ S.toRepresentation, g ≠ 0 := by
  let : AddCommGroup S.toSubmodule := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup M.range.toSubmodule := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup Z := Module.addCommMonoidToAddCommGroup ℂ
  let R : Representation.IntertwiningMap S.toRepresentation M.range.toRepresentation := {
    toLinearMap := M.toLinearMap.rangeRestrict
    isIntertwining' := fun g => by apply LinearMap.ext; intro z; apply Subtype.ext; exact LinearMap.congr_fun (M.isIntertwining' g) z }
  have sur : Function.Surjective R := M.toLinearMap.surjective_rangeRestrict
  let inc : Representation.IntertwiningMap U.toRepresentation M.range.toRepresentation := {
    toLinearMap := Submodule.inclusion hU, isIntertwining' := fun _ => rfl }
  obtain ⟨g,hg⟩ := intertwining_lift_surjective R sur (inc.comp f)
  refine ⟨g,?_⟩
  intro e; apply hf; apply Representation.IntertwiningMap.ext; apply LinearMap.ext
  intro x; apply Subtype.ext
  have H := congrArg (fun T : Representation.IntertwiningMap τ M.range.toRepresentation => (T x).val) hg.symm
  change (f x).val = (R (g x)).val at H
  rw [e] at H
  exact H.trans (congrArg Subtype.val (map_zero R))

#print axioms subrange_support
end
end KiwiLean.S0047
