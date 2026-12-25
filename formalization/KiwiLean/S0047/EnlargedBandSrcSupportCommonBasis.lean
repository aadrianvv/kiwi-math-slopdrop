import OAI.RepresentationTheory.Saxl.Model
import OAI.RepresentationTheory.Saxl.SpechtDuality
import OAI.RepresentationTheory.UniversalSquare.Contraction.PolynomialDetection
import OAI.RepresentationTheory.UniversalSquare.Support.CommonBasis

/-! Scoped Apache-2.0 port from OpenAI Universal Tensor Squares, Support/CommonBasis.
https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/RepresentationTheory/UniversalSquare/Support/CommonBasis.lean .
Only dependencies of the enlarged-staircase marked band are included; see
formalization/optional/s0047-split-square/LICENSE-openai-math. -/

namespace OAI

/-! Common Basis. -/

section

noncomputable section
open scoped TensorProduct
namespace Saxl

theorem wordMap_common_invertible {ι : Type*} [Fintype ι] (n : ι → ℕ) (d : ℕ)
    (x y : ∀ i, WordSpace (n i) d)
    (h : ∀ i, ∃ L : Fin d → Fin d → ℂ,
      dotProduct (wordMap L (x i)) (y i) ≠ 0) :
    ∃ L : Fin d → Fin d → ℂ, (Matrix.of L).det ≠ 0 ∧
      ∀ i, dotProduct (wordMap L (x i)) (y i) ≠ 0 := by
  have hp (i) : pairingPolynomial (x i) (y i) ≠ 0 := by
    obtain ⟨L,hL⟩ := h i
    intro hz
    apply hL
    rw [← pairingPolynomial_eval, hz, map_zero]
  obtain ⟨v,hv,hp⟩ := finite_polynomials_common_point
    (fun i => pairingPolynomial (x i) (y i)) hp
    (Matrix.mvPolynomialX (Fin d) (Fin d) ℂ).det
    (Matrix.det_mvPolynomialX_ne_zero (Fin d) ℂ)
  refine ⟨fun a b => v (a,b), ?_, ?_⟩
  · exact (Matrix.eval_det_mvPolynomialX (Fin d) ℂ v) ▸ hv
  · intro i
    exact (pairingPolynomial_eval (x i) (y i) (fun a b => v (a,b))) ▸ hp i

end Saxl
end
end

end OAI
