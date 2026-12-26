import KiwiLean.S0047.Middle27CompactAtoms00
import KiwiLean.S0047.Middle27CompactAtoms01
import KiwiLean.S0047.Middle27CompactAtoms02
import KiwiLean.S0047.Middle27CompactAtoms04
import KiwiLean.S0047.Middle27CompactAtoms26

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem compact11 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,4,1,1]) := by
  have P1 := single (v:=[7,4,3,1]) (y:=[7,7,1]) part4111y7
    part332y71 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,7,7,4,1]) part6221y74
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,4,1,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact17 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [9,5,4,4,4,1]) := by
  have P1 := pair (v:=[8,6,4]) (y:=[9,5,4]) part32211y54
    part333y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[9,5,4,4,4]) P1
    part3221y44 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[9,5,4,4,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact32 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,5,5,4,4,2]) := by
  have P1 := pair (v:=[8,6,4]) (y:=[7,5,4,2]) part32211y54
    part333y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,1,1]) (y:=[7,5,5,4,2]) P1
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,5,5,4,4,2]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact38 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,5,5,4,2,2,2]) := by
  have P1 := pair (v:=[8,6,4]) (y:=[7,5,4,2]) part32211y54
    part333y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,1,1]) (y:=[7,5,5,4,2]) P1
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,5,5,4,2,2,2]) P2
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3


#print axioms compact11
#print axioms compact17
#print axioms compact32
#print axioms compact38
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
