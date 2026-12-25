import KiwiLean.S0047.EnlargedAdjPortCore
import KiwiLean.S0047.EnlargedMarkedShape
import OAI.RepresentationTheory.Saxl.BandFactorization
import OAI.RepresentationTheory.Saxl.BandSupport
import OAI.RepresentationTheory.Saxl.DominatedQuotient
import OAI.RepresentationTheory.Saxl.Model
import OAI.RepresentationTheory.Saxl.SignEquivalence
import OAI.RepresentationTheory.Saxl.StaircaseTensor

/-! Scoped Apache-2.0 port from OpenAI Universal Tensor Squares, Support/PairSwap.
https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/RepresentationTheory/UniversalSquare/Support/PairSwap.lean .
Only dependencies of the enlarged-staircase marked band are included; see
formalization/optional/s0047-split-square/LICENSE-openai-math. -/

namespace OAI

/-! Pair Swap. -/

section

noncomputable section
open scoped TensorProduct
namespace Saxl

def tensorCommIntertwiner {G X Y : Type*} [Group G]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (ρ : Representation ℂ G X) (σ : Representation ℂ G Y) :
    (ρ.tprod σ).Equiv (σ.tprod ρ) where
  __ := TensorProduct.comm ℂ X Y
  isIntertwining' g := by
    ext x y
    rfl

def pairFlip (n d e : ℕ) : (wordRep n (d*e)).Equiv (wordRep n (e*d)) :=
  (wordTensorEquiv n d e).symm.trans
    ((tensorCommIntertwiner (wordRep n d) (wordRep n e)).trans (wordTensorEquiv n e d))

lemma pairFlip_tensor (n d e : ℕ) (x : WordSpace n d) (y : WordSpace n e) :
    pairFlip n d e (wordTensor n d e (x ⊗ₜ[ℂ] y)) =
      wordTensor n e d (y ⊗ₜ[ℂ] x) := by
  change wordTensor n e d (TensorProduct.comm ℂ _ _
    ((wordTensor n d e).symm (wordTensor n d e (x ⊗ₜ[ℂ] y)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

lemma pairWordMap_injective {n a b c d : ℕ}
    (F : Representation.IntertwiningMap (wordRep n a) (wordRep n b))
    (G : Representation.IntertwiningMap (wordRep n c) (wordRep n d))
    (hF : Function.Injective F) (hG : Function.Injective G) :
    Function.Injective (pairWordMap F G) :=
  (wordTensor n b d).injective.comp
    ((TensorProduct.map_injective_of_flat_flat _ _ hF hG).comp
      (wordTensor n a c).symm.injective)

def rowColumnTransposeMap {n : ℕ} {μ : YoungDiagram} (_tableau : Tableau n μ) :
    Representation.IntertwiningMap
      (wordRep n (μ.transpose.transpose.colLen 0 * μ.transpose.colLen 0))
      (wordRep n (μ.transpose.colLen 0 * μ.colLen 0)) :=
  (pairFlip n _ _).toIntertwiningMap.comp
    (pairWordMap (letterLift (Fin.cast (congrArg (fun ν : YoungDiagram => ν.colLen 0)
      (YoungDiagram.transpose_transpose μ)))) (Representation.IntertwiningMap.id _))

lemma rowColumnTransposeMap_word {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ) :
    rowColumnTransposeMap t (rowColumnWord (transposeTableau t)) = rowColumnWord t := by
  unfold rowColumnTransposeMap rowColumnWord
  change pairFlip n _ _ (pairWordMap _ _ (wordTensor _ _ _ (_ ⊗ₜ[ℂ] _))) = _
  rw [pairWordMap_tensor, polytabloid_doubleTranspose, pairFlip_tensor]
  rfl

lemma rowColumnTransposeMap_injective {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ) :
    Function.Injective (rowColumnTransposeMap t) := by
  apply (pairFlip n _ _).injective.comp
  apply pairWordMap_injective
  · exact letterLift_injective _ (Fin.cast_injective _)
  · exact Function.injective_id

end Saxl
end
end

end OAI
