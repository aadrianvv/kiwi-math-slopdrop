import KiwiLean.S0047.Middle27CompactAtoms00
import KiwiLean.S0047.Middle27CompactAtoms02
import KiwiLean.S0047.Middle27CompactAtoms04
import KiwiLean.S0047.Middle27CompactAtoms12
import KiwiLean.S0047.Middle27CompactAtoms13
import KiwiLean.S0047.Middle27CompactAtoms19
import KiwiLean.S0047.Middle27CompactAtoms23
import KiwiLean.S0047.Middle27CompactAtoms24

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem compact4 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,3,3]) := by
  have P1 := pair (v:=[8,4,3,2]) (y:=[7,7,3]) part4321y73
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,3,3]) P1
    part6211y73 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact5 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,6,4,3]) := by
  have P1 := pair (v:=[8,4,3,2]) (y:=[7,7,3]) part4321y73
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,6,4,3]) P1
    part6211y64 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact9 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,6,5,5,4]) := by
  have P1 := pair (v:=[8,4,3,2]) (y:=[7,5,5]) part4321y55
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,6,5,5,4]) P1
    part6211y64 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact18 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [8,6,4,4,4,1]) := by
  have P1 := pair (v:=[5,4,2,1,1]) (y:=[4,4,4,1]) part531y441
    part22y4 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,2,1]) (y:=[8,4,4,4,1]) P1
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[8,6,4,4,4,1]) P2
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3


#print axioms compact4
#print axioms compact5
#print axioms compact9
#print axioms compact18
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
