import KiwiLean.S0047.CutWordGeometry
import OAI.RepresentationTheory.Saxl.DominatedQuotient
namespace KiwiLean.S0047.Cut
noncomputable section
open OAI.Saxl
open scoped TensorProduct

/-- Embed the signed smaller orbit into the actual shifted alphabet and choose a cyclic
eigen-generator for its given target, before doing any LR gluing. -/
theorem shifted_signed_seed (h s : ℕ) {ν : YoungDiagram} (t : Tableau (staircase h).card ν)
    (p : Bool) (H : HasSignedCyclic t p) :
    ∃ v : WordSpace (staircase h).card ((staircase (h+s)).colLen 0 * (staircase (h+s)).colLen 0),
      v ∈ cyclic (wordRep _ _) (shiftedStairWord h s) ∧ pairFlip _ _ v = flipSign ℂ p • v ∧
        ∃ f : Representation.IntertwiningMap (spechtRep t) (cyclic (wordRep _ _) v).toRepresentation, f ≠ 0 := by
  classical
  obtain ⟨f,hf⟩ := H
  let R := wordRep (staircase h).card ((staircase h).colLen 0 * (staircase h).colLen 0)
  let inc : Representation.IntertwiningMap (signedCyclic h p).toRepresentation R := {
    toLinearMap := (signedCyclic h p).toSubmodule.subtype, isIntertwining' := fun _ => rfl }
  let U := spechtSub t
  have hs : ∀ z ∈ U.toSubmodule, star z ∈ U.toSubmodule := fun _ hz => cyclic_star _ (polytabloid_real t) hz
  let P := subrepProject U hs
  let L := pairLift (n:=(staircase h).card) (highLetter h s)
  let T := L.comp (inc.comp (f.comp P))
  let x : Specht t := ⟨polytabloid t,mem_cyclic _ _⟩
  have hP : P (polytabloid t) = x := subrepProject_subtype U hs x
  have hv : T (polytabloid t) = L (f x).val := by change L (f (P (polytabloid t))).val = _; rw [hP]
  have hi : Function.Injective L := pairLift_injective _ (highLetter_injective h s)
  let := specht_irreducible t
  have fi : Function.Injective f := (Representation.IsIrreducible.injective_or_eq_zero (W:=(signedCyclic h p).toSubmodule) f).resolve_right hf
  have hn : L (f x).val ≠ 0 := by
    intro he
    have e : (f x).val = 0 := hi (he.trans (map_zero L).symm)
    exact polytabloid_ne_zero t (congrArg Subtype.val (fi ((Subtype.ext e).trans (map_zero f).symm)))
  refine ⟨T (polytabloid t),?_,?_,cyclicMap T (polytabloid t),?_⟩
  · rw [hv]
    exact intertwiner_cyclic_mem L (staircaseWord h) _ (f x).property.1
  · rw [hv,flip_lift]
    have he := Module.End.mem_eigenspace_iff.mp (f x).property.2
    change pairFlip _ _ (f x).val = flipSign ℂ p • (f x).val at he
    rw [he,map_smul]
  · intro he
    have e := congrArg (fun M : Representation.IntertwiningMap (spechtRep t)
      (cyclic (wordRep _ _) (T (polytabloid t))).toRepresentation => (M x).val) he
    change T (polytabloid t) = 0 at e
    exact hn (hv.symm.trans e)

#print axioms shifted_signed_seed
end
end KiwiLean.S0047.Cut
