import KiwiLean.S0047.Middle27CompactAtoms00
import KiwiLean.S0047.Middle27CompactAtoms02
import KiwiLean.S0047.Middle27CompactAtoms04
import KiwiLean.S0047.Middle27CompactAtoms06
import KiwiLean.S0047.Middle27CompactAtoms08
import KiwiLean.S0047.Middle27CompactAtoms09
import KiwiLean.S0047.Middle27CompactAtoms10
import KiwiLean.S0047.Middle27CompactAtoms17
import KiwiLean.S0047.Middle27CompactAtoms27

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem relax {α μ : YoungDiagram} (H : Both α μ) : SomeSign α μ := ⟨true,H true⟩

theorem compact26 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,6,5,5,2,2]) := by
  have P1 := single (v:=[8,6,2,2,1]) (y:=[7,5,5,2]) (relax part5211y72)
    part4222y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,6,5,5,2,2]) part431y62
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact3 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,6,5,2]) := by
  have P1 := single (v:=[8,4,2,2]) (y:=[7,7,2]) part4111y7
    part4221y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,6,5,2]) part6311y65
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact8 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [8,5,5,5,4]) := by
  have P1 := single (v:=[6,4,3]) (y:=[8,5]) part311y5
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,1,1]) (y:=[8,5,5,5]) part42211y55
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[8,5,5,5,4]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact25 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [8,5,5,5,2,2]) := by
  have P1 := single (v:=[6,4,3]) (y:=[8,5]) part311y5
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,1,1]) (y:=[8,5,5,5]) part42211y55
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[8,5,5,5,2,2]) P2
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3


#print axioms compact26
#print axioms compact3
#print axioms compact8
#print axioms compact25
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
