import KiwiLean.S0047.Middle27CompactAtoms00
import KiwiLean.S0047.Middle27CompactAtoms05
import KiwiLean.S0047.Middle27CompactAtoms06
import KiwiLean.S0047.Middle27CompactAtoms10
import KiwiLean.S0047.Middle27CompactAtoms12
import KiwiLean.S0047.Middle27CompactAtoms14

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem relax {α μ : YoungDiagram} (H : Both α μ) : SomeSign α μ := ⟨true,H true⟩

theorem compact36 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,2,2,1,1]) := by
  have P1 := single (v:=[7,6,3,2]) (y:=[7,7,2,2]) (relax part432y72)
    part4221y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[7,7,7,2,2,1]) part4211y71
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,2,2,1,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact33 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [8,5,5,3,3,3]) := by
  have P1 := pair (v:=[6,5,3,2]) (y:=[5,5,3,3]) part431y53
    part422y53 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,1]) (y:=[8,5,5,3,3]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[8,5,5,3,3,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact22 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,2,2,2]) := by
  have P1 := single (v:=[8,6,2,2]) (y:=[7,7,2,2]) part4221y72
    part4221y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,2,2,2]) part4311y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact16 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [10,4,4,4,4,1]) := by
  have P1 := single (v:=[7,6,3,2]) (y:=[10,4,4]) part422y44
    part4321ya (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,2,1]) (y:=[10,4,4,4,4]) part4211y44
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[10,4,4,4,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3


#print axioms compact36
#print axioms compact33
#print axioms compact22
#print axioms compact16
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
