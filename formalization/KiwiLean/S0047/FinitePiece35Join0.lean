import KiwiLean.S0047.FinitePiece35Low
import KiwiLean.S0047.FinitePiece35Mid
import KiwiLean.S0047.FinitePiece35Upper
import KiwiLean.S0047.FinitePiece35Last

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtyFive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem relax {α μ : YoungDiagram} (H : Both α μ) : SomeSign α μ := ⟨true,H true⟩

theorem compact0 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [9,9,7,7,3]) := by
  have P1 := pair (v:=[10,5,3,3,2]) (y:=[9,7,7]) part54221y77
    part51111y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,9,7,7,3]) P1
    part72111y93 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact1 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,8,8,3]) := by
  have P1 := pair (v:=[10,7,5,1,1]) (y:=[8,8,8]) part5332111y88
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,1,1]) (y:=[8,8,8,8]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,8,8,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact2 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [9,9,7,6,4]) := by
  have P1 := single (v:=[10,5,3,3,1]) (y:=[9,7,6]) part51111y9
    part44221y76 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,9,7,6,4]) part72211y94
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact3 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [10,7,7,7,4]) := by
  have P1 := pair (v:=[8,5,3,3,2]) (y:=[7,7,7]) part5522y77
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[10,7,7,7]) P1
    part52111ya (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[10,7,7,7,4]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact4 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,8,7,4]) := by
  have P1 := pair (v:=[10,7,5,2,1,1,1]) (y:=[8,8,7,4]) part33321y84
    part74211y87 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,8,7,4]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact5 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [9,9,7,5,5]) := by
  have P1 := pair (v:=[10,5,3,3,2]) (y:=[9,9,5]) part54221y95
    part51111y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,9,7,5,5]) P1
    part72111y75 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact6 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [10,7,7,6,5]) := by
  have P1 := pair (v:=[10,7,3,3,2]) (y:=[7,7,6,5]) part5521y76
    part422211y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[10,7,7,6,5]) P1
    part52111ya (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact7 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,8,6,5]) := by
  have P1 := single (v:=[7,5,3,1]) (y:=[8,8]) part332y8
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,2,1,1]) (y:=[8,8,8,5]) part432211y85
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,8,6,5]) P2
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact8 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [9,7,7,7,5]) := by
  have P1 := pair (v:=[10,5,3,3,2]) (y:=[9,7,7]) part54221y77
    part51111y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,7,7,7,5]) P1
    part72111y75 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact9 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,7,7,5]) := by
  have P1 := pair (v:=[10,7,5,2,1,1,1]) (y:=[8,7,7,5]) part72211y85
    part43331y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,7,7,5]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact10 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,7,7,7,6]) := by
  have P1 := single (v:=[7,4,3,1]) (y:=[8,7]) part4111y7
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,2,1,1]) (y:=[8,7,7,7]) part532211y77
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,7,7,7,6]) P2
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact11 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [7,7,7,7,7]) := by
  have P1 := pair (v:=[10,5,2,2,1,1]) (y:=[7,7,7]) part622211y77
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,7,7,7,7]) P1
    part7331y77 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact12 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,8,8,2,1]) := by
  have P1 := pair (v:=[10,7,5,2,1,1]) (y:=[8,8,8,2]) part42211y82
    part63331y88 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[8,8,8,8,2]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,8,8,2,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact13 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,8,7,3,1]) := by
  have P1 := pair (v:=[10,7,5,1]) (y:=[8,8,7]) part4332111y87
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,1]) (y:=[8,8,8,7]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[8,8,8,7,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,8,7,3,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact14 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,8,6,4,1]) := by
  have P1 := single (v:=[7,5,3,1]) (y:=[8,8]) part332y8
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,2,1,1]) (y:=[8,8,8,4]) part43221y84
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[8,8,8,6,4]) P2
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,8,6,4,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact15 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,7,7,4,1]) := by
  have P1 := single (v:=[7,4,3,1]) (y:=[8,7]) part4111y7
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,2,1,1,1]) (y:=[8,7,7,4]) part33221y74
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[8,8,7,7,4]) P2
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,7,7,4,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact16 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,8,5,5,1]) := by
  have P1 := pair (v:=[7,4,2,1]) (y:=[8,5,1]) part321y51
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,6,4,2,1,1,1]) (y:=[8,8,5,1]) P1
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,2,1]) (y:=[8,8,8,5,1]) P2
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,8,5,5,1]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact17 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,7,7,7,5,1]) := by
  have P1 := single (v:=[7,4,3,1]) (y:=[8,7]) part4111y7
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,2,2,1]) (y:=[8,7,7,7]) part63221y77
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[8,7,7,7,5]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,7,7,7,5,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact18 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [7,7,7,7,6,1]) := by
  have P1 := pair (v:=[10,7,5,3,2,1]) (y:=[7,7,7,7]) part43322y77
    part65111y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[7,7,7,7,6]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,7,7,7,6,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact19 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [9,7,7,7,3,2]) := by
  have P1 := single (v:=[10,7,5,1]) (y:=[9,7,7]) part333y9
    part4322111y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,1,1]) (y:=[9,7,7,7,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,7,7,7,3,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact20 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,8,5,4,2]) := by
  have P1 := pair (v:=[7,4,2,1]) (y:=[8,4,2]) part321y42
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,6,4,2,1,1,1]) (y:=[8,8,4,2]) P1
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,2,1]) (y:=[8,8,8,4,2]) P2
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,8,5,4,2]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact21 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [13,5,5,5,5,2]) := by
  have P1 := pair (v:=[10,7,5,2,1]) (y:=[13,5,5,2]) part43221y552
    part53311yd (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[13,5,5,5,5,2]) P1
    part33211y55 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact22 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [12,6,5,5,5,2]) := by
  have P1 := single (v:=[7,6,3,2]) (y:=[12,6]) part321y6
    part4422yc (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,6,4,3,2,2,1]) (y:=[12,6,5,2]) part421y52
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,2,1]) (y:=[12,6,5,5,2]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[12,6,5,5,5,2]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact23 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [11,7,5,5,5,2]) := by
  have P1 := single (v:=[7,6,4,2,1,1]) (y:=[11,5,5]) part622y55
    part4331yb (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,2,2,1]) (y:=[11,7,5,5,2]) part3321y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[11,7,5,5,5,2]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact24 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [10,8,5,5,5,2]) := by
  have P1 := pair (v:=[7,3,2]) (y:=[5,5,2]) part3211y52
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,6,4,2,1,1,1]) (y:=[10,5,5,2]) P1
    part4321ya (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,2,1]) (y:=[10,8,5,5,2]) P2
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[10,8,5,5,5,2]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact25 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [9,9,5,5,5,2]) := by
  have P1 := single (v:=[7,4,3,2]) (y:=[9,5,2]) part311y5
    (relax part4421y92) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,2,2,1]) (y:=[9,9,5,5,2]) part632111y95
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,9,5,5,5,2]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact26 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [10,7,6,5,5,2]) := by
  have P1 := pair (v:=[7,6,4,2]) (y:=[10,7,2]) part432y72
    part4321ya (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,6,4,3,2,2,1]) (y:=[10,7,6,2]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,2,1]) (y:=[10,7,6,5,2]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[10,7,6,5,5,2]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact27 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [9,7,7,5,5,2]) := by
  have P1 := single (v:=[6,2,2]) (y:=[5,5]) part311y5
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[6,3,3,3,2,2]) (y:=[9,5,5]) part333y9
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := single (v:=[10,7,5,2,1,1]) (y:=[9,7,5,5]) part4111y7
    P2 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,7,7,5,5,2]) part3321y72
    P3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact28 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [7,7,7,7,5,2]) := by
  have P1 := single (v:=[7,4,3,2]) (y:=[7,7,2]) part4111y7
    (relax part432y72) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,2,2,1]) (y:=[7,7,7,7,2]) part632111y77
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,7,7,7,5,2]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact29 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,8,4,4,3]) := by
  have P1 := pair (v:=[10,7,5,1,1]) (y:=[8,8,4,4]) part33321y84
    part53211y84 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,1,1]) (y:=[8,8,8,4,4]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,8,4,4,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact30 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,7,5,4,3]) := by
  have P1 := pair (v:=[7,3,2]) (y:=[5,4,3]) part3211y43
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,3,3,3,2,2]) (y:=[8,5,4,3]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,2,1,1,1]) (y:=[8,7,5,4,3]) P2
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,7,5,4,3]) P3
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact31 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [7,7,7,7,4,3]) := by
  have P1 := single (v:=[8,5,3,3,1,1]) (y:=[7,7,7]) part4111y7
    part6422y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,1,1]) (y:=[7,7,7,7,4]) part6221y74
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,7,7,7,4,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact32 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [12,5,5,5,5,3]) := by
  have P1 := single (v:=[8,6,3,2,2,1]) (y:=[12,5,5]) part622y55
    part53211yc (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,1,1]) (y:=[12,5,5,5,5]) part5311y55
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[12,5,5,5,5,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact33 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [10,7,5,5,5,3]) := by
  have P1 := pair (v:=[7,6,3,2,1,1]) (y:=[7,5,5,3]) part4321y73
    part622y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,2,2,1]) (y:=[10,7,5,5,3]) P1
    part4321ya (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[10,7,5,5,5,3]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact34 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,7,7,5,5,3]) := by
  have P1 := single (v:=[7,2,2,1]) (y:=[7,5]) part311y5
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,6,4,2,1,1,1]) (y:=[7,7,5,3]) part433y73
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,2,1]) (y:=[8,7,7,5,3]) P2
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,7,7,5,5,3]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact35 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,7,4,4,4]) := by
  have P1 := single (v:=[7,4,3,1,1]) (y:=[8,4,4]) part332y8
    part5111y44 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,2,1,1,1]) (y:=[8,7,4,4,4]) part33221y74
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,7,4,4,4]) P2
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact36 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,7,7,5,4,4]) := by
  have P1 := pair (v:=[5,4,3,3,2,2]) (y:=[8,7,4]) part542y74
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,1]) (y:=[8,7,7,4]) P1
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[8,7,7,5,4]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,7,7,5,4,4]) P3
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

#print axioms compact0

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyFive
