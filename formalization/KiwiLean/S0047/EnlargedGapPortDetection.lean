import OAI.RepresentationTheory.UniversalSquare.Specht.RepeatedColumns
import OAI.RepresentationTheory.UniversalSquare.Contraction.GeneralDetection
import OAI.RepresentationTheory.UniversalSquare.Contraction.PolynomialDetection
/-! Scoped Lean 4.35 port of Specht/DualPolytabloid from OpenAI's Universal Tensor Squares.
https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/RepresentationTheory/UniversalSquare .
Apache-2.0; see formalization/optional/s0047-split-square/LICENSE-openai-math.
Global imports are replaced with the exact dependencies of these declarations. -/
namespace OAI.Saxl
noncomputable section
open scoped TensorProduct

theorem specht_to_cyclic_of_vector_pair {n d : ℕ} {μ : YoungDiagram}
    (t : Tableau n μ) (x : Specht t) (L : Fin (μ.colLen 0) → Fin d → ℂ)
    (u : WordSpace n d)
    (h : dotProduct (wordMap L x.val) u ≠ 0) :
    ∃ F : Representation.IntertwiningMap (spechtRep t)
      (cyclic (wordRep n d) u).toRepresentation, F ≠ 0 := by
  let pr := subrepProject (spechtSub t)
    (fun _ hx => cyclic_star _ (polytabloid_real t) hx)
  let F : Representation.IntertwiningMap
      (cyclic (wordRep n d) u).toRepresentation (spechtRep t) :=
    pr.comp ((wordMap (fun b a => L a b)).comp (subrepInclusion _))
  apply specht_map_back_of_nonzero _ t F
  intro hz
  have hp := subrepProject_pair (spechtSub t)
    (fun _ hx => cyclic_star _ (polytabloid_real t) hx)
    (wordMap (fun b a => L a b) u) x
  have he : pr (wordMap (fun b a => L a b) u) = 0 :=
    congrArg (fun H : Representation.IntertwiningMap
      (cyclic (wordRep n d) u).toRepresentation (spechtRep t) =>
      H ⟨u, mem_cyclic _ _⟩) hz
  rw [he] at hp
  change dotProduct (0 : WordSpace n (μ.colLen 0)) x.val =
    dotProduct (wordMap (fun b a => L a b) u) x.val at hp
  rw [zero_dotProduct] at hp
  rw [wordMap_pair_transpose, dotProduct_comm] at h
  exact h hp.symm

end
end OAI.Saxl

