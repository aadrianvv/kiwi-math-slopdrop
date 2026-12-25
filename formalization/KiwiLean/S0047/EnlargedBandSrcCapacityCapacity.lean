import OAI.RepresentationTheory.Saxl.Model

/-! Scoped Apache-2.0 port from OpenAI Universal Tensor Squares, Capacity/Capacity.
https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/RepresentationTheory/UniversalSquare/Capacity/Capacity.lean .
Only dependencies of the enlarged-staircase marked band are included; see
formalization/optional/s0047-split-square/LICENSE-openai-math. -/

namespace OAI

/-! Capacity. -/

section

noncomputable section

namespace UniversalTensorSquare

open Saxl

def bandCapacity (μ : YoungDiagram) (d q : ℕ) : ℕ :=
  ∑ k ∈ Finset.range q, (μ.colLen k - d) / 2

end UniversalTensorSquare
end
end

end OAI
