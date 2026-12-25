import OAI.RepresentationTheory.Saxl.CoordinateSector
import OAI.RepresentationTheory.Saxl.Model
import OAI.RepresentationTheory.Saxl.PathAlternation
import OAI.RepresentationTheory.Saxl.PositionSplit
import OAI.RepresentationTheory.Saxl.StaircaseTensor
import OAI.RepresentationTheory.UniversalSquare.Support.WordRelabel

/-! Scoped Apache-2.0 port from OpenAI Universal Tensor Squares, Support/WordRelabel.
https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/RepresentationTheory/UniversalSquare/Support/WordRelabel.lean .
Only dependencies of the enlarged-staircase marked band are included; see
formalization/optional/s0047-split-square/LICENSE-openai-math. -/

namespace OAI

/-! Word Relabel. -/

section

noncomputable section
namespace Saxl
open scoped TensorProduct

lemma altWord_relabel {n m d : ℕ} {α : Type*} (e : Fin n ≃ Fin m)
    (c : Fin n → α) (a : Fin n → Fin d) :
    relabelWord e (altWord (fiberGroup c) a) =
      altWord (fiberGroup (c ∘ e.symm)) (a ∘ e.symm) := by
  ext w
  exact altWord_fiber_relabel e.symm c a w

lemma coordinateProjection_wordTensor {n a b : ℕ}
    (P : (Fin n → Fin a) → Prop) (Q : (Fin n → Fin b) → Prop)
    (x : WordSpace n a) (y : WordSpace n b) :
    coordinateProjection (fun w => P (splitLeft w) ∧ Q (splitRight w))
        (wordTensor n a b (x ⊗ₜ[ℂ] y)) =
      wordTensor n a b (coordinateProjection P x ⊗ₜ[ℂ] coordinateProjection Q y) := by
  classical
  ext w
  simp only [coordinateProjection_apply, wordTensor_tmul]
  by_cases hp : P (splitLeft w) <;> by_cases hq : Q (splitRight w) <;> simp [hp,hq]

end Saxl
end
end

end OAI
