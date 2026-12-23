import KiwiLean.S0047.SignedContractionKernel
import OAI.RepresentationTheory.Saxl.SupportSeparation

/-! A coordinate-letter mask acts on every tensor position. It is an actual
intertwiner of word representations, not an external assumption on multiplicities. -/
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl
open scoped TensorProduct

def wordMask {n d : ℕ} (H : Fin d → Prop) :
    Representation.IntertwiningMap (wordRep n d) (wordRep n d) where
  toLinearMap := coordinateProjection (fun w => ∀ i, H (w i))
  isIntertwining' g := by
    classical
    apply LinearMap.ext
    intro x; funext w
    have e : (∀ i, H ((w ∘ g) i)) ↔ ∀ i, H (w i) :=
      ⟨fun h i => by simpa using h (g.symm i),fun h i => h (g i)⟩
    change coordinateProjection (fun w : Fin n → Fin d => ∀ i,H (w i)) (wordRep n d g x) w = coordinateProjection (fun w : Fin n → Fin d => ∀ i,H (w i)) x (w ∘ g)
    simp only [coordinateProjection_apply, e]; rfl

theorem wordMask_star {n d : ℕ} (H : Fin d → Prop) (x : WordSpace n d) :
    star (wordMask H x) = wordMask H (star x) := by
  classical
  funext w
  change star (coordinateProjection _ x w) = coordinateProjection _ (star x) w
  simp only [coordinateProjection_apply, Pi.star_apply]
  split <;> simp_all only [star_zero]

theorem wordMask_split {k l n d : ℕ} (H : Fin d → Prop) (e : Fin n ≃ Fin k ⊕ Fin l)
    (x : WordSpace k d) (y : WordSpace l d) :
    wordMask H (positionProduct e x y) = positionProduct e (wordMask H x) (wordMask H y) := by
  classical
  funext w
  have E : (∀ i, H (w i)) ↔ (∀ i, H (leftWord e w i)) ∧ ∀ j, H (rightWord e w j) := by
    constructor
    · exact fun h => ⟨fun i => h (e.symm (.inl i)),fun j => h (e.symm (.inr j))⟩
    · rintro ⟨h,h'⟩ i
      rcases hi : e i with l | r
      · simpa only [leftWord, ← hi, Equiv.symm_apply_apply] using h l
      · simpa only [rightWord, ← hi, Equiv.symm_apply_apply] using h' r
  change coordinateProjection _ (positionProduct e x y) w = coordinateProjection _ x (leftWord e w) * coordinateProjection _ y (rightWord e w)
  by_cases h : ∀ i, H (leftWord e w i) <;> by_cases h' : ∀ i, H (rightWord e w i) <;>
    simp [coordinateProjection_apply, E, h, h', positionProduct]

def swapLetter {d : ℕ} (a : Fin (d*d)) : Fin (d*d) :=
  finProdFinEquiv ((finProdFinEquiv.symm a).2,(finProdFinEquiv.symm a).1)

theorem wordMask_flip {n d : ℕ} (H : Fin (d*d) → Prop) (hH : ∀ a, H (swapLetter a) ↔ H a)
    (x : WordSpace n (d*d)) : pairFlip n d (wordMask H x) = wordMask H (pairFlip n d x) := by
  classical
  funext w
  have e : (∀ i, H (swapWord w i)) ↔ ∀ i, H (w i) :=
    forall_congr' (fun i => hH (w i))
  change coordinateProjection (fun w : Fin n → Fin (d*d) => ∀ i,H (w i)) x (swapWord w) = coordinateProjection (fun w : Fin n → Fin (d*d) => ∀ i,H (w i)) (pairFlip n d x) w
  simp only [coordinateProjection_apply,e]; rfl

/-- The subrepresentation of the actual p-sector after an arbitrary equivariant word
compression A. In particular A may be an alphabet inclusion followed by a letter mask. -/
def compressedMap {n e : ℕ} {α : YoungDiagram} (a : Tableau n α) (p : Bool)
    (A : Representation.IntertwiningMap (wordRep n (α.colLen 0 * α.colLen 0)) (wordRep n e)) :
    Representation.IntertwiningMap (signedSquare (spechtRep a) p).toRepresentation (wordRep n e) :=
  let R := (spechtRep a).tprod (spechtRep a)
  let E : Subrepresentation R := signedSquare (spechtRep a) p
  let inc : Representation.IntertwiningMap E.toRepresentation R := {
    toLinearMap := E.toSubmodule.subtype, isIntertwining' := fun _ => rfl }
  A.comp ((spechtTensorMap a a).comp inc)

def CompressedOccurrence {n e : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ) (p : Bool)
    (A : Representation.IntertwiningMap (wordRep n (α.colLen 0 * α.colLen 0)) (wordRep n e)) : Prop :=
  ∃ f : Representation.IntertwiningMap (spechtRep t) (compressedMap a p A).range.toRepresentation, f ≠ 0

theorem signedPair_compressed_mem {n e : ℕ} {α : YoungDiagram} (a u v : Tableau n α) (p : Bool)
    (A : Representation.IntertwiningMap (wordRep n (α.colLen 0 * α.colLen 0)) (wordRep n e)) :
    A (signedPair p u v) ∈ (compressedMap a p A).range := by
  obtain ⟨z,hz⟩ := signed_raw_range a u v p
  change spechtTensorMap a a z = signedPair p u v at hz
  have hz' : z ∈ (signedSquare (spechtRep a) p).toSubmodule := by
    apply Module.End.mem_eigenspace_iff.mpr
    apply spechtTensorMap_injective a a
    change spechtTensorMap a a (TensorProduct.comm ℂ _ _ z) = spechtTensorMap a a (flipSign ℂ p • z)
    rw [←pairFlip_spechtTensorMap,map_smul,hz,pairFlip_signedPair]
  exact ⟨⟨z,hz'⟩,congrArg A hz⟩

#print axioms wordMask_split
#print axioms wordMask_flip
end
end KiwiLean.S0047.Contraction
