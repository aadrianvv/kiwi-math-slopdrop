import KiwiLean.S0047.EnlargedTwistedBandDef
import KiwiLean.S0047.EnlargedAdjacentMasked
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction IntervalPacket Shape

theorem band_adjacent {D r:ℕ} {μ:YoungDiagram} (hr:2≤r)
    (area:μ.card=2*r+1) (height:μ.colLen 0≤4) (room:(ShortColumns.shape r 1).transpose.colLen 0≤D):
    Within D (r-1) (r+1) (ShortColumns.shape r 1).transpose μ:=by
  let a:=Balance.neighborTableau r
  let t:=canonicalTableau μ area
  obtain ⟨p,hp⟩:=adjacent_projected hr a t height room
  have E:outputBand D (r-1) (r+1)=(fun i=>Balance.output i∈Set.Icc r (r+1)):=by
    funext i;apply propext
    change (r-1<Balance.output i ∧ Balance.output i≤r+1) ↔ r≤Balance.output i ∧ Balance.output i≤r+1
    omega
  refine ⟨p,?_⟩
  rw [E]
  exact Masked.of_one a t hp

#print axioms band_adjacent

end
end KiwiLean.S0047.ColumnLR
