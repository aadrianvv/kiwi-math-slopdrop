import OAI.RepresentationTheory.Saxl.CyclicSector
import OAI.RepresentationTheory.Saxl.DominatedQuotient
/-!
Scoped port of OpenAI's Universal Tensor Squares (Band/OneExtra, Support/AttachmentTransfer, Support/PairSwap),
https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/RepresentationTheory/UniversalSquare .
Apache-2.0; see formalization/optional/s0047-split-square/LICENSE-openai-math.
Only declarations used by the adjacent-column projection are included.
-/
namespace OAI.Saxl
noncomputable section
open scoped TensorProduct

lemma intertwining_comp_ne_zero {G X Y Z : Type*} [Group G]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
    {ρ : Representation ℂ G X} {σ : Representation ℂ G Y} {τ : Representation ℂ G Z}
    (F : Representation.IntertwiningMap σ τ) (hF : Function.Injective F)
    (f : Representation.IntertwiningMap ρ σ) (hf : f ≠ 0) : F.comp f ≠ 0 := by
  intro hz
  apply hf
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply hF
  have hh := congrArg (fun H => H x) hz
  exact hh.trans (map_zero F).symm

lemma transposeTableau_move {n : ℕ} {α : YoungDiagram} (s t : Tableau n α) :
    tableauMove (transposeTableau s) (transposeTableau t) = tableauMove s t := by
  ext i
  rfl

theorem subrepresentation_embeds_of_le_range {G X Y : Type*}
    [Group G] [Finite G] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ G X} {σ : Representation ℂ G Y}
    (F : Representation.IntertwiningMap ρ σ) (S : Subrepresentation σ) (hS : S ≤ F.range) :
    ∃ f : Representation.IntertwiningMap S.toRepresentation ρ, Function.Injective f := by
  let Q : Representation.IntertwiningMap ρ F.range.toRepresentation :=
    { toLinearMap := F.toLinearMap.rangeRestrict
      isIntertwining' := by
        intro g
        ext x
        exact LinearMap.congr_fun (F.isIntertwining' g) x }
  have hQ : Function.Surjective Q := by
    rintro ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  let I : Representation.IntertwiningMap S.toRepresentation F.range.toRepresentation :=
    { toLinearMap := S.toSubmodule.inclusion hS
      isIntertwining' := fun _ => rfl }
  obtain ⟨f,hf⟩ := intertwining_lift_surjective Q hQ I
  refine ⟨f, ?_⟩
  intro x y he
  apply Subtype.ext
  have hx := congrArg (fun H => (H x).val) hf
  have hy := congrArg (fun H => (H y).val) hf
  change (Q (f x)).val = x.val at hx
  change (Q (f y)).val = y.val at hy
  exact hx.symm.trans ((congrArg (fun z => (Q z).val) he).trans hy)

def pairWordMap {n a b c d : ℕ}
    (F : Representation.IntertwiningMap (wordRep n a) (wordRep n b))
    (G : Representation.IntertwiningMap (wordRep n c) (wordRep n d)) :
    Representation.IntertwiningMap (wordRep n (a*c)) (wordRep n (b*d)) :=
  (wordTensorEquiv n b d).toIntertwiningMap.comp
    ((F.tensor G).comp (wordTensorEquiv n a c).symm.toIntertwiningMap)

lemma pairWordMap_tensor {n a b c d : ℕ}
    (F : Representation.IntertwiningMap (wordRep n a) (wordRep n b))
    (G : Representation.IntertwiningMap (wordRep n c) (wordRep n d))
    (x : WordSpace n a) (y : WordSpace n c) :
    pairWordMap F G (wordTensor n a c (x ⊗ₜ[ℂ] y)) =
      wordTensor n b d (F x ⊗ₜ[ℂ] G y) := by
  change wordTensor n b d (TensorProduct.map F.toLinearMap G.toLinearMap
    ((wordTensor n a c).symm (wordTensor n a c (x ⊗ₜ[ℂ] y)))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
  rfl

lemma polytabloid_doubleTranspose {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ) :
    letterLift (Fin.cast (congrArg (fun ν : YoungDiagram => ν.colLen 0)
      (YoungDiagram.transpose_transpose μ)))
      (polytabloid (transposeTableau (transposeTableau t))) = polytabloid t := by
  rw [polytabloid_eq_altWord, letterLift_altWord, polytabloid_eq_altWord]
  rfl

end
end OAI.Saxl
