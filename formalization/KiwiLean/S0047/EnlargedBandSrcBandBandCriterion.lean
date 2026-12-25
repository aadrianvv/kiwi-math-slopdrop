import KiwiLean.S0047.EnlargedAdjPortShort
import KiwiLean.S0047.EnlargedBandSrcBandBandSplit
import KiwiLean.S0047.EnlargedBandSrcSpechtShortColumns
import KiwiLean.S0047.EnlargedMarkedFactor
import KiwiLean.S0047.EnlargedMarkedShape
import OAI.RepresentationTheory.Saxl.Model

/-! Scoped Apache-2.0 port from OpenAI Universal Tensor Squares, Band/BandCriterion.
https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/RepresentationTheory/UniversalSquare/Band/BandCriterion.lean .
Only dependencies of the enlarged-staircase marked band are included; see
formalization/optional/s0047-split-square/LICENSE-openai-math. -/

namespace OAI

/-! Band Criterion. -/

section

noncomputable section
namespace Saxl.ShortColumns

lemma card (b δ : ℕ) (hδ : δ ≤ 1) : (shape b δ).card = 2*b+δ := by
  have h (n : ℕ) (t : Tableau n (shape b δ)) : (shape b δ).card = n := by
    simpa only [Fintype.card_fin, Fintype.card_coe, YoungDiagram.card] using
      (Fintype.card_congr t).symm
  rcases (by omega : δ = 0 ∨ δ = 1) with rfl | rfl
  · simpa only [Nat.add_zero] using h _ (evenTableau b)
  · exact h _ (oddTableau b)

end Saxl.ShortColumns
namespace UniversalTensorSquare
open Saxl

lemma candidateBandSize_eq {n M b δ r : ℕ} (hM : 4 ≤ M) (hδ : δ ≤ 1)
    (hr : r = 2*b+δ) (t : Tableau n (candidate M b δ)) :
    candidateBandSize t = 2*M-1+2*r := by
  let s := canonicalTableau (ShortColumns.shape b δ) ((ShortColumns.card b δ hδ).trans hr.symm)
  simpa only [Fintype.card_fin, Fintype.card_sum] using
    Fintype.card_congr (candidateBandSplit hM t s s)

end UniversalTensorSquare
end
end

end OAI
