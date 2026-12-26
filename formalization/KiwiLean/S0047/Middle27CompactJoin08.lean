import KiwiLean.S0047.Middle27CompactAtoms00
import KiwiLean.S0047.Middle27CompactAtoms04
import KiwiLean.S0047.Middle27CompactAtoms12
import KiwiLean.S0047.Middle27CompactAtoms13
import KiwiLean.S0047.Middle27CompactAtoms16
import KiwiLean.S0047.Middle27CompactAtoms17
import KiwiLean.S0047.Middle27CompactAtoms22
import KiwiLean.S0047.Middle27CompactAtoms28

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem compact29 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,5,5,5,3,2]) := by
  have P1 := single (v:=[6,4,3,2]) (y:=[5,5,5]) part311y5
    part442y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,1]) (y:=[7,5,5,5,2]) part5211y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,5,5,5,3,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact34 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,4,4,4,4,4]) := by
  have P1 := pair (v:=[6,4,4,3,1,1]) (y:=[7,4,4,4]) part6311y74
    part44y44 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,1,1]) (y:=[7,4,4,4,4]) P1
    part22y4 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,4,4,4,4,4]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact6 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,5,5,3]) := by
  have P1 := pair (v:=[8,4,3,2]) (y:=[7,7,3]) part4321y73
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,5,5,3]) P1
    part6211y55 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact10 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,5,5,5,5]) := by
  have P1 := pair (v:=[8,4,3,2]) (y:=[7,5,5]) part4321y55
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,5,5,5,5]) P1
    part6211y55 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2


#print axioms compact29
#print axioms compact34
#print axioms compact6
#print axioms compact10
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
