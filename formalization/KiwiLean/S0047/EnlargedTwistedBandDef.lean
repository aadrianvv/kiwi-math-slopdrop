import KiwiLean.S0047.EnlargedProjectedShape
import KiwiLean.S0047.EnlargedAdjPortNeighbor
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction Shape

def outputBand (D lo hi:ℕ) (i:Fin (D*D)):Prop:=lo<Balance.output i ∧ Balance.output i≤hi
def Within (D lo hi:ℕ) (α μ:YoungDiagram):Prop:=∃p,Masked (outputBand D lo hi) α μ p


end
end KiwiLean.S0047.ColumnLR
