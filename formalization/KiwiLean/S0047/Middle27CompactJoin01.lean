import KiwiLean.S0047.Middle27CompactAtoms00
import KiwiLean.S0047.Middle27CompactAtoms02
import KiwiLean.S0047.Middle27CompactAtoms03

namespace KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem relax {α μ : YoungDiagram} (H : Both α μ) : SomeSign α μ := ⟨true,H true⟩

theorem compact0 (part86421y777 : Both (rowsShape [8,6,4,2,1]) (columnShape [7,7,7])) : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,6]) := by
  have P1 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,7,6]) part86421y777
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P1

theorem compact20 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [8,5,5,4,4,1]) := by
  have P1 := single (v:=[5,3,1]) (y:=[5,4]) part22y4
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[5,4,2,1,1]) (y:=[5,4,4]) part22y4
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := single (v:=[8,6,4,2,1]) (y:=[8,5,4,4]) part332y8
    P2 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[8,5,5,4,4,1]) part321y51
    P3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact23 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,6,3,2,2]) := by
  have P1 := pair (v:=[8,6,4]) (y:=[7,7,2,2]) part3321y72
    (relax part3321y72) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,2,1]) (y:=[7,7,6,2,2]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,6,3,2,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact24 : Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,5,4,2,2]) := by
  have P1 := pair (v:=[8,6,4]) (y:=[7,7,2,2]) part3321y72
    (relax part3321y72) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,4,3,1,1]) (y:=[7,7,5,2,2]) P1
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,4,3,2,2,1,1]) (y:=[7,7,5,4,2,2]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3


#print axioms compact0
#print axioms compact20
#print axioms compact23
#print axioms compact24
end
end KiwiLean.S0047.FiniteCore.Slim27.Pieces.TwentySeven
