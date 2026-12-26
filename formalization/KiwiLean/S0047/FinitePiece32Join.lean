import KiwiLean.S0047.FinitePiece32Low
import KiwiLean.S0047.FinitePiece32Upper

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtyTwo
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem relax {α μ : YoungDiagram} (H : Both α μ) : SomeSign α μ := ⟨true,H true⟩

theorem compact0 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,8,8,8]) := by
  have P1 := pair (v:=[9,6,5,3,1]) (y:=[8,8,8]) part544111y88
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,8,8,8]) P1
    part4211y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact1 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,8,8,6,2]) := by
  have P1 := pair (v:=[9,6,5,3,1]) (y:=[8,8,6,2]) part52111y82
    part4433y86 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,8,8,6,2]) P1
    part4211y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact2 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,8,8,5,3]) := by
  have P1 := single (v:=[7,5,3,1]) (y:=[8,8]) part332y8
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,1,1]) (y:=[8,8,8,5]) part54211y85
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,8,8,5,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact3 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,7,7,7,3]) := by
  have P1 := single (v:=[7,4,3,1]) (y:=[8,7]) part4111y7
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,1,1]) (y:=[8,7,7,7]) part55211y77
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,7,7,7,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact4 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,8,8,4,4]) := by
  have P1 := pair (v:=[9,6,5,3,1]) (y:=[8,8,4,4]) part5331y84
    part44211y84 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,8,8,4,4]) P1
    part4211y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact5 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,8,6,6,4]) := by
  have P1 := pair (v:=[9,6,5,3,1]) (y:=[8,6,6,4]) part5331y84
    (relax part44211y66) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,8,6,6,4]) P1
    part4211y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact6 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,7,7,6,4]) := by
  have P1 := pair (v:=[9,6,5,3,2]) (y:=[8,7,6,4]) part5331y84
    (relax part54211y76) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,7,7,6,4]) P1
    part4111y7 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact7 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,7,7,7,4]) := by
  have P1 := pair (v:=[9,6,5,3,2]) (y:=[7,7,7,4]) part542111y77
    part533y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,7,7,4]) P1
    part4111y7 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact8 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,7,6,6,5]) := by
  have P1 := pair (v:=[9,6,5,3,1]) (y:=[7,6,6,5]) part5331y66
    part44211y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,7,6,6,5]) P1
    part4211y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact9 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,7,7,6,5]) := by
  have P1 := pair (v:=[9,6,5,3,2]) (y:=[7,7,6,5]) part5331y75
    (relax part54211y76) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,7,6,5]) P1
    part4111y7 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact10 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,6,6,6,6]) := by
  have P1 := pair (v:=[9,6,5,3,1]) (y:=[6,6,6,6]) part5331y66
    (relax part44211y66) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,6,6,6,6]) P1
    part4211y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact11 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,7,6,6,6]) := by
  have P1 := pair (v:=[9,6,5,4,1,1]) (y:=[7,7,6,6]) part63211y76
    part4441y76 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,6,6,6]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact12 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,7,7,7,3,1]) := by
  have P1 := pair (v:=[9,6,5,4,3,1]) (y:=[7,7,7,7]) part6431y77
    (relax part55211y77) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,2,1,1]) (y:=[7,7,7,7,3]) P1
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,7,7,3,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact13 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,7,6,6,4,1]) := by
  have P1 := pair (v:=[8,6,5,3,2]) (y:=[8,6,6,4]) part5331y84
    part5421y66 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,2,1,1]) (y:=[8,7,6,6,4]) P1
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,7,6,6,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact14 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,7,7,6,4,1]) := by
  have P1 := pair (v:=[8,6,5,3,2]) (y:=[7,7,6,4]) part54211y76
    part533y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,2,1,1]) (y:=[7,7,7,6,4]) P1
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,7,6,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact15 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,6,6,6,5,1]) := by
  have P1 := single (v:=[6,5,3]) (y:=[8,6]) part321y6
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,4,2,1]) (y:=[8,6,6,6]) part44211y66
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1]) (y:=[8,6,6,6,5]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,6,6,6,5,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact16 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,7,6,6,5,1]) := by
  have P1 := pair (v:=[8,6,5,3,2]) (y:=[7,6,6,5]) part5331y66
    part5421y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,2,1,1]) (y:=[7,7,6,6,5]) P1
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,6,6,5,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact17 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,6,6,6,6,1]) := by
  have P1 := pair (v:=[8,6,5,3,2]) (y:=[6,6,6,6]) part5331y66
    part5421y66 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,2,1,1]) (y:=[7,6,6,6,6]) P1
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,6,6,6,6,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact18 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,8,8,4,2,2]) := by
  have P1 := pair (v:=[7,5,4,3,1]) (y:=[8,8,4]) part543y84
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,2,1,1]) (y:=[8,8,8,4]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,8,8,4,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact19 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,8,6,6,2,2]) := by
  have P1 := single (v:=[7,5,3,1]) (y:=[8,8]) part332y8
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,2,1,1]) (y:=[8,8,6,6]) part44211y66
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,8,6,6,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact20 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,7,7,7,2,2]) := by
  have P1 := pair (v:=[9,6,5,4,2,1,1]) (y:=[7,7,7,7]) part73211y77
    part5441y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,7,7,2,2]) P1
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact21 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,8,8,3,3,2]) := by
  have P1 := pair (v:=[7,5,5,3,1]) (y:=[8,8,3,2]) part5311y82
    part443y83 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,1,1]) (y:=[8,8,8,3,2]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,8,8,3,3,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact22 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,7,7,6,3,2]) := by
  have P1 := pair (v:=[7,5,5,3,2]) (y:=[7,7,6,2]) part4311y72
    part553y76 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,1,1]) (y:=[7,7,7,6,2]) P1
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,7,6,3,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact23 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,7,7,5,4,2]) := by
  have P1 := single (v:=[5,5,3,2,1]) (y:=[7,5,4]) part22y4
    part543y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,2]) (y:=[7,7,5,4,2]) part4311y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,7,5,4,2]) P2
    part4111y7 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact24 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,6,6,6,4,2]) := by
  have P1 := single (v:=[5,4,1]) (y:=[6,4]) part22y4
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[6,4,4,3,1]) (y:=[6,6,4,2]) part431y62
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,1,1]) (y:=[8,6,6,4,2]) P2
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,6,6,6,4,2]) P3
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact25 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,7,6,6,4,2]) := by
  have P1 := single (v:=[5,5,3,2,1]) (y:=[6,6,4]) part22y4
    part543y66 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,2]) (y:=[7,6,6,4,2]) part4311y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,6,6,4,2]) P2
    part4111y7 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact26 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,6,6,6,5,2]) := by
  have P1 := pair (v:=[6,5,4,3,2]) (y:=[6,6,6,2]) part431y62
    part552y66 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,2,1]) (y:=[7,6,6,6,2]) P1
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,6,6,6,5,2]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact27 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,7,7,4,3,3]) := by
  have P1 := single (v:=[6,3,1,1]) (y:=[7,4]) part22y4
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[7,5,4,1,1,1]) (y:=[8,7,4]) part332y8
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,1,1]) (y:=[8,7,7,4,3]) part532y73
    P2 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,7,7,4,3,3]) P3
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact28 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,7,7,5,3,3]) := by
  have P1 := pair (v:=[7,5,5,3,2]) (y:=[7,7,5,3]) part5311y73
    part543y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,1,1]) (y:=[7,7,7,5,3]) P1
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,7,5,3,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact29 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,7,7,4,4,3]) := by
  have P1 := pair (v:=[7,5,5,3,2]) (y:=[7,7,4,4]) part5411y74
    part533y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,3,1,1]) (y:=[7,7,7,4,4]) P1
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,7,4,4,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact30 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,6,6,4,4,4]) := by
  have P1 := pair (v:=[6,4,4,3,1]) (y:=[6,4,4,4]) part5311y64
    part44y44 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,1,1]) (y:=[8,6,4,4,4]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,6,6,4,4,4]) P2
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact31 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,7,6,4,4,4]) := by
  have P1 := pair (v:=[6,4,2,1,1,1]) (y:=[7,4,4]) part6311y74
    part22y4 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,1,1]) (y:=[7,7,4,4,4]) P1
    part443y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,6,4,4,4]) P2
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact32 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,7,7,4,3,3,1]) := by
  have P1 := single (v:=[5,5,2,1,1]) (y:=[7,4,3]) part22y4
    (relax part532y73) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,2]) (y:=[7,7,4,3,3]) part433y73
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1]) (y:=[7,7,7,4,3,3]) P2
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,7,4,3,3,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact33 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,7,7,5,2,2,2]) := by
  have P1 := pair (v:=[7,5,4,3,2]) (y:=[7,7,5,2]) part5211y72
    part543y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,4,2,1,1]) (y:=[7,7,7,5,2]) P1
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,7,5,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact34 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [8,6,6,6,2,2,2]) := by
  have P1 := single (v:=[5,4,1]) (y:=[6,2,2]) part22y22
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[6,4,4,3,1]) (y:=[6,6,2,2,2]) part431y62
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,1,1]) (y:=[8,6,6,2,2,2]) P2
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,6,6,6,2,2,2]) P3
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact35 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,7,7,4,3,2,2]) := by
  have P1 := single (v:=[5,5,3]) (y:=[7,4,2]) part22y4
    part333y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,5,5,3,2]) (y:=[7,7,4,2,2]) part4311y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,1,1]) (y:=[7,7,7,4,2,2]) P2
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,7,4,3,2,2]) P3
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact36 : Both (rowsShape [9,6,5,4,3,2,1,1,1]) (columnShape [7,7,7,3,3,3,2]) := by
  have P1 := single (v:=[5,4,3]) (y:=[7,3,2]) part21y3
    part333y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,5,5,3,2]) (y:=[7,7,3,3,2]) part5311y73
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,4,3,1,1]) (y:=[7,7,7,3,3,2]) P2
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,7,3,3,3,2]) P3
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

#print axioms compact0
end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyTwo
