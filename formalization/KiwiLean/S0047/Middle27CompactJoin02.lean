import KiwiLean.S0047.Middle27CompactAtoms00
import KiwiLean.S0047.Middle27CompactAtoms01
import KiwiLean.S0047.Middle27CompactAtoms02
import KiwiLean.S0047.Middle27CompactAtoms03
import KiwiLean.S0047.Middle27CompactAtoms04
import KiwiLean.S0047.Middle27CompactAtoms12
import KiwiLean.S0047.Middle27CompactAtoms24
import KiwiLean.S0047.Middle27CompactAtoms25

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem compact13 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,5,5,2,1]) := by
  have P1 := pair (v:=[8,4,3,1]) (y:=[7,7,2]) part3321y72
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,7,5,5,2]) P1
    part622y55 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,5,5,2,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact21 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,5,5,5,4,1]) := by
  have P1 := pair (v:=[8,4,3,1]) (y:=[7,5,4]) part3321y54
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,5,5,5,4]) P1
    part622y55 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,5,5,5,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact37 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,5,5,5,2,2,1]) := by
  have P1 := pair (v:=[8,6,4,1]) (y:=[7,5,5,2]) part432y72
    part33211y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,5,5,5,2,2]) P1
    part322y52 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,5,5,5,2,2,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact12 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,3,2,1]) := by
  have P1 := pair (v:=[7,4,3,2]) (y:=[7,7,2]) part432y72
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,7,7,3,2]) P1
    part6211y73 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,3,2,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3


#print axioms compact13
#print axioms compact21
#print axioms compact37
#print axioms compact12
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
