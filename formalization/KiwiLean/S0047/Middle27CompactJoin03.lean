import KiwiLean.S0047.Middle27CompactAtoms00
import KiwiLean.S0047.Middle27CompactAtoms02
import KiwiLean.S0047.Middle27CompactAtoms04
import KiwiLean.S0047.Middle27CompactAtoms05
import KiwiLean.S0047.Middle27CompactAtoms11
import KiwiLean.S0047.Middle27CompactAtoms24
import KiwiLean.S0047.Middle27CompactAtoms29

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem compact14 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,5,4,3,1]) := by
  have P1 := pair (v:=[7,4,3,2]) (y:=[7,5,4]) part432y54
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,7,5,4,3]) P1
    part6211y73 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,5,4,3,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact35 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,3,1,1,1]) := by
  have P1 := pair (v:=[7,4,3,2]) (y:=[7,7,1,1]) part432y711
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,7,7,3,1,1]) P1
    part6211y73 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,3,1,1,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact1 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,5,1]) := by
  have P1 := pair (v:=[8,3,2,2]) (y:=[7,7,1]) part4211y71
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,5,1]) P1
    part6411y75 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact28 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [8,5,5,4,3,2]) := by
  have P1 := single (v:=[6,4,3]) (y:=[8,5]) part311y5
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[6,5,4,3,1,1]) (y:=[8,5,5,2]) part421y52
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,1]) (y:=[8,5,5,4,2]) P2
    part22y4 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[8,5,5,4,3,2]) P3
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4


#print axioms compact14
#print axioms compact35
#print axioms compact1
#print axioms compact28
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
