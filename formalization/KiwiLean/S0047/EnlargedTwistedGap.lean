import KiwiLean.S0047.EnlargedTwistedBandDef
import KiwiLean.S0047.EnlargedAdjacentMasked
import KiwiLean.S0047.EnlargedGapPortSupport
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction IntervalPacket Shape

theorem band_gap_two {D r:ℕ} {μ:YoungDiagram} (hr:1≤r)
    (area:μ.card=2*r+2) (height:μ.colLen 0≤4) (odd:∃j,μ.colLen j%2=1)
    (room:(ShortColumns.shape r 2).transpose.colLen 0≤D):
    Within D (r-1) (2*r+3) (ShortColumns.shape r 2).transpose μ:=by
  let a:=canonicalTableau (ShortColumns.shape r 2).transpose ((YoungDiagram.card_transpose _).trans (Balance.short_card r 2))
  let t:=canonicalTableau μ area
  obtain ⟨p,hp⟩:=output_projected_some_sign a t room _ (Balance.two_paths r a a μ t height odd)
  have E:outputBand D (r-1) (2*r+3)=(fun i=>Balance.output i∈Set.Icc r (2*r+3)):=by
    funext i;apply propext
    change (r-1<Balance.output i ∧ Balance.output i≤2*r+3) ↔ r≤Balance.output i ∧ Balance.output i≤2*r+3
    omega
  refine ⟨p,?_⟩
  rw [E]
  exact Masked.of_one a t hp

#print axioms band_gap_two

end
end KiwiLean.S0047.ColumnLR
