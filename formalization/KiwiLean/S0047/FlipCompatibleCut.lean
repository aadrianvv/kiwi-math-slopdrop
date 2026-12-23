import KiwiLean.S0047.CyclicOrthogonality
import OAI.RepresentationTheory.Saxl.CyclicSector
import OAI.RepresentationTheory.Saxl.HighProjection

/-! OpenAI's actual same-high packet projection is a quotient in each exchange sign
of the cyclic staircase. The target here is the cyclic orbit of the projected generator,
not the full ambient word space. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl
open scoped TensorProduct

lemma sameHigh_flip (n d s : ℕ) (v : WordSpace n (d*d)) :
    pairFlip n d (sameHighProjection n d d s v) = sameHighProjection n d d s (pairFlip n d v) := by
  classical
  funext w
  have E : (∀ i, s ≤ (splitLeft (swapWord w) i).val ↔ s ≤ (splitRight (swapWord w) i).val) ↔
      (∀ i, s ≤ (splitLeft w i).val ↔ s ≤ (splitRight w i).val) := by
    simp only [swapWord,splitLeft_merge,splitRight_merge]
    exact ⟨fun h i => (h i).symm,fun h i => (h i).symm⟩
  change (if (∀ i, s ≤ (splitLeft (swapWord w) i).val ↔ s ≤ (splitRight (swapWord w) i).val) then v (swapWord w) else 0) = _
  change _ = (if (∀ i, s ≤ (splitLeft w i).val ↔ s ≤ (splitRight w i).val) then v (swapWord w) else 0)
  split_ifs with h k k
  · rfl
  · exact False.elim (k (E.mp h))
  · exact False.elim (h (E.mpr k))
  · rfl

def signedCutMap (m s : ℕ) (p : Bool) : Representation.IntertwiningMap
    (signedCyclic m p).toRepresentation
    (wordRep (staircase m).card ((staircase m).colLen 0 * (staircase m).colLen 0)) := by
  let R := wordRep (staircase m).card ((staircase m).colLen 0 * (staircase m).colLen 0)
  let inc : Representation.IntertwiningMap (signedCyclic m p).toRepresentation R := {
    toLinearMap := (signedCyclic m p).toSubmodule.subtype, isIntertwining' := fun _ => rfl }
  exact (sameHighProjection _ _ _ s).comp inc

theorem signedCutMap_range (m s : ℕ) (p : Bool)
    (w : WordSpace (staircase m).card ((staircase m).colLen 0 * (staircase m).colLen 0)) :
    w ∈ (signedCutMap m s p).range ↔
      w ∈ cyclic (wordRep _ _) (sameHighProjection _ _ _ s (staircaseWord m)) ∧
        pairFlip _ _ w = flipSign ℂ p • w := by
  let A := sameHighProjection (staircase m).card ((staircase m).colLen 0) ((staircase m).colLen 0) s
  let F := pairFlip (staircase m).card ((staircase m).colLen 0)
  let S := staircaseCyclic m
  have comm (z) : F (A z) = A (F z) := sameHigh_flip _ _ s z
  constructor
  · rintro ⟨z,hz⟩
    change A z.val = w at hz
    obtain ⟨hs,he⟩ := z.property
    have hh : F z.val = flipSign ℂ p • z.val := Module.End.mem_eigenspace_iff.mp he
    rw [←hz]
    exact ⟨intertwiner_cyclic_mem A (staircaseWord m) z.val hs,(comm z.val).trans (by rw [hh,map_smul])⟩
  · rintro ⟨hc,he⟩
    obtain ⟨z,hz⟩ := cyclicMap_surjective A (staircaseWord m) ⟨w,hc⟩
    have h : A z.val = w := congrArg Subtype.val hz
    let x := (2:ℂ)⁻¹ • (z.val + flipSign ℂ p • F z.val)
    have hx : x ∈ S.toSubmodule := S.toSubmodule.smul_mem _ (S.toSubmodule.add_mem z.property
      (S.toSubmodule.smul_mem _ (pairFlip_mem_cyclic m z.property)))
    have hh : F x = flipSign ℂ p • x := by
      have hf : F (F z.val) = z.val := pairFlip_involutive _ _ z.val
      unfold x
      rw [map_smul,map_add,map_smul,hf]
      cases p <;> simp [flipSign] <;> module
    refine ⟨⟨x,hx,Module.End.mem_eigenspace_iff.mpr hh⟩,?_⟩
    change A x = w
    have hf : A (F z.val) = flipSign ℂ p • w := (comm z.val).symm.trans ((congrArg F h).trans he)
    unfold x
    rw [map_smul,map_add,map_smul,h,hf,smul_smul]
    cases p <;> simp [flipSign] <;> rw [←add_smul] <;> norm_num

#print axioms signedCutMap_range
end
end KiwiLean.S0047
