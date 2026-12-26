import KiwiLean.S0047.Middle27CompactAtoms00
import KiwiLean.S0047.Middle27CompactAtoms04
import KiwiLean.S0047.Middle27CompactAtoms05
import KiwiLean.S0047.Middle27CompactAtoms06
import KiwiLean.S0047.Middle27CompactAtoms09
import KiwiLean.S0047.Middle27CompactAtoms10
import KiwiLean.S0047.Middle27CompactAtoms17
import KiwiLean.S0047.Middle27CompactAtoms28

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem compact15 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [8,5,5,5,3,1]) := by
  have P1 := single (v:=[8,6,2,2]) (y:=[8,5,5]) part4211y8
    part4222y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[8,5,5,5,3]) part431y53
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[8,5,5,5,3,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact31 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [8,5,4,4,4,2]) := by
  have P1 := pair (v:=[6,4,3,2]) (y:=[5,4,4,2]) part421y52
    part431y44 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,1,1]) (y:=[8,5,4,4,2]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[8,5,4,4,4,2]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact2 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,4,2]) := by
  have P1 := single (v:=[8,4,2,2]) (y:=[7,7,2]) part4111y7
    part4221y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,4,2]) part6311y74
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact27 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,5,3,3,2]) := by
  have P1 := single (v:=[6,4,3,2]) (y:=[7,5,3]) part311y5
    part442y73 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,1]) (y:=[7,7,5,3,2]) part5211y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,5,3,3,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3


#print axioms compact15
#print axioms compact31
#print axioms compact2
#print axioms compact27
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
