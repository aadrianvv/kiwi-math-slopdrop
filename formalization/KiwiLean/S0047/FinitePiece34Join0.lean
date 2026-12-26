import KiwiLean.S0047.FinitePiece34Low
import KiwiLean.S0047.FinitePiece34Mid
import KiwiLean.S0047.FinitePiece34x13
import KiwiLean.S0047.FinitePiece34x14
import KiwiLean.S0047.FinitePiece34x15
import KiwiLean.S0047.FinitePiece34x16

namespace KiwiLean.S0047.FiniteCore.Pieces
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem relax {α μ : YoungDiagram} (H : Both α μ) : SomeSign α μ := ⟨true,H true⟩

theorem compact0 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,8,8,2]) := by
  have P1 := pair (v:=[9,7,5,3,2]) (y:=[8,8,8,2]) part42211y82
    part5533y88 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,8,8,2]) P1
    part4211y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact1 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,8,7,3]) := by
  have P1 := pair (v:=[7,6,5,3,2]) (y:=[8,8,7]) part5541y87
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,1]) (y:=[8,8,8,7]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,8,7,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact2 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,8,6,4]) := by
  have P1 := single (v:=[7,5,3,1]) (y:=[8,8]) part332y8
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,1,1]) (y:=[8,8,8,6]) part54221y86
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,8,6,4]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact3 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,7,7,4]) := by
  have P1 := single (v:=[7,5,3,1]) (y:=[8,8]) part332y8
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,1,1]) (y:=[8,8,7,7]) part54221y77
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,7,7,4]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact4 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,8,5,5]) := by
  have P1 := single (v:=[6,6,4]) (y:=[8,8]) part332y8
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,2,2]) (y:=[8,8,8,5]) part432211y85
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,8,5,5]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact5 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,7,6,5]) := by
  have P1 := single (v:=[6,6,4]) (y:=[8,8]) part332y8
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,2,2]) (y:=[8,8,7,6]) part432211y76
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,7,6,5]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact6 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,7,7,5]) := by
  have P1 := pair (v:=[9,7,5,3,2]) (y:=[7,7,7,5]) part5331y75
    (relax part54221y77) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,7,7,5]) P1
    part4211y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact7 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,6,6,6]) := by
  have P1 := pair (v:=[9,7,5,4,2,1]) (y:=[8,8,6,6]) part5441y86
    part63221y86 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,6,6,6]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact8 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,7,6,6]) := by
  have P1 := pair (v:=[9,7,5,3,2]) (y:=[7,7,6,6]) part553y76
    (relax part432211y76) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,7,6,6]) P1
    part4211y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact9 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,7,7,7,6]) := by
  have P1 := pair (v:=[9,7,5,4,2,1]) (y:=[7,7,7,7]) part63221y77
    part5441y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,7,7,6]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact10 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,8,8,1,1]) := by
  have P1 := pair (v:=[7,7,5,3,2]) (y:=[8,8,8]) part5542y88
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2]) (y:=[8,8,8,8]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,8,8,8,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,8,8,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact11 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,8,7,2,1]) := by
  have P1 := pair (v:=[8,7,5,3,2]) (y:=[8,8,7,2]) part5221y82
    part5433y87 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,8,8,7,2]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,8,7,2,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact12 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,8,6,3,1]) := by
  have P1 := single (v:=[6,6,4]) (y:=[8,8]) part332y8
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2]) (y:=[8,8,8,6]) part532211y86
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,8,8,6,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,8,6,3,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact13 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,7,7,3,1]) := by
  have P1 := single (v:=[6,6,4]) (y:=[8,8]) part332y8
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2]) (y:=[8,8,7,7]) part532211y77
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,8,7,7,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,7,7,3,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact14 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,8,5,4,1]) := by
  have P1 := single (v:=[6,6,4]) (y:=[8,8]) part332y8
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,7,5,4,2,2]) (y:=[8,8,8,4]) part43221y84
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,8,8,5,4]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,8,5,4,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact15 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,7,6,4,1]) := by
  have P1 := single (v:=[7,5,3,1]) (y:=[8,8]) part332y8
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,7,5,4,3,1,1]) (y:=[8,8,7,6]) part5422y76
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,8,7,6,4]) P2
    part22y4 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,7,6,4,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact16 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,7,7,4,1]) := by
  have P1 := single (v:=[7,4,3,1]) (y:=[8,7]) part4111y7
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,7,5,4,3,1,1]) (y:=[8,7,7,7]) part5522y77
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,7,7,7,4]) P2
    part22y4 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,7,7,4,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact17 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,7,5,5,1]) := by
  have P1 := single (v:=[6,6,4]) (y:=[8,8]) part332y8
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,7,5,4,2,2]) (y:=[8,8,7,5]) part43221y75
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,8,7,5,5]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,7,5,5,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact18 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,6,6,5,1]) := by
  have P1 := single (v:=[6,6,4]) (y:=[8,8]) part332y8
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,7,5,4,2,2]) (y:=[8,8,6,6]) part43221y66
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,8,6,6,5]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,6,6,5,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact19 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,7,6,5,1]) := by
  have P1 := pair (v:=[8,7,5,3,2]) (y:=[7,7,6,5]) part5331y75
    (relax part5422y76) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,7,7,6,5]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,7,6,5,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact20 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,7,7,7,5,1]) := by
  have P1 := pair (v:=[8,7,5,4,2,2]) (y:=[7,7,7,7]) part6431y77
    part6422y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[7,7,7,7,5]) P1
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,7,7,5,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact21 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,6,6,6,1]) := by
  have P1 := single (v:=[6,5,3]) (y:=[8,6]) part321y6
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,7,5,4,2,1]) (y:=[8,7,6,6]) part44221y76
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,7,6,6,6]) P2
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,6,6,6,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact22 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,7,7,6,6,1]) := by
  have P1 := single (v:=[9,5,4,2]) (y:=[7,7,6]) part4111y7
    part43321y76 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[7,7,7,6,6]) part7321y76
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,7,6,6,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact23 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,8,6,2,2]) := by
  have P1 := single (v:=[7,5,3,1]) (y:=[8,8]) part332y8
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,1,1]) (y:=[8,8,8,6]) part54221y86
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,8,6,2,2]) P2
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact24 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,7,7,2,2]) := by
  have P1 := single (v:=[7,5,3,1]) (y:=[8,8]) part332y8
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,1,1]) (y:=[8,8,7,7]) part54221y77
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,7,7,2,2]) P2
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact25 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,8,5,3,2]) := by
  have P1 := single (v:=[6,6,4]) (y:=[8,8]) part332y8
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,6,5,4,2,2]) (y:=[8,8,8,2]) part4321y82
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,1]) (y:=[8,8,8,5,2]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,8,5,3,2]) P3
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact26 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,7,6,3,2]) := by
  have P1 := pair (v:=[7,6,5,3,2]) (y:=[8,7,6,2]) part4321y82
    (relax part553y76) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,1]) (y:=[8,8,7,6,2]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,7,6,3,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

#print axioms compact0
end
end KiwiLean.S0047.FiniteCore.Pieces
