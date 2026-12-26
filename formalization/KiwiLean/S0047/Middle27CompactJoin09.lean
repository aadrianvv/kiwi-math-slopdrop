import KiwiLean.S0047.Middle27CompactAtoms00
import KiwiLean.S0047.Middle27CompactAtoms01
import KiwiLean.S0047.Middle27CompactAtoms04
import KiwiLean.S0047.Middle27CompactAtoms07
import KiwiLean.S0047.Middle27CompactAtoms15
import KiwiLean.S0047.Middle27CompactAtoms18
import KiwiLean.S0047.Middle27CompactAtoms20
import KiwiLean.S0047.Middle27CompactAtoms21

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem compact30 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [9,4,4,4,4,2]) := by
  have P1 := pair (v:=[8,6,4,1]) (y:=[9,4,4,2]) part42211y442
    part333y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[9,4,4,4,4,2]) P1
    part3221y44 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact7 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,5,4,4]) := by
  have P1 := pair (v:=[8,6,4,2,2]) (y:=[7,7,4,4]) part52211y74
    part533y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,5,4,4]) P1
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact19 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,4,4,4,1]) := by
  have P1 := pair (v:=[8,6,4,3,1]) (y:=[7,7,4,4]) part542y74
    part43211y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,7,4,4,4]) P1
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,4,4,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3


#print axioms compact30
#print axioms compact7
#print axioms compact19
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
