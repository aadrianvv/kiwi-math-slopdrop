import KiwiLean.S0047.FinitePiece33Low
import KiwiLean.S0047.FinitePiece33Mid
import KiwiLean.S0047.FinitePiece33Upper

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem relax {α μ : YoungDiagram} (H : Both α μ) : SomeSign α μ := ⟨true,H true⟩

theorem compact0 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [9,7,7,7,3]) := by
  have P1 := single (v:=[9,7,5,1,1]) (y:=[9,7,7]) part333y9
    (relax part532211y77) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,7,7,7,3]) part3322y73
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact1 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [9,7,7,6,4]) := by
  have P1 := single (v:=[9,7,5,1]) (y:=[9,7,6]) part333y9
    (relax part432211y76) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,7,7,6,4]) part33221y74
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact2 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [8,7,7,7,4]) := by
  have P1 := pair (v:=[9,7,5,2,1,1]) (y:=[7,7,7,4]) part6311y74
    part43322y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,7,7,7,4]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact3 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [9,7,7,5,5]) := by
  have P1 := pair (v:=[9,5,3,3,1]) (y:=[9,7,5]) part4422y75
    part51111y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,7,7,5,5]) P1
    part7221y75 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact4 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [10,6,6,6,5]) := by
  have P1 := pair (v:=[6,5,3,2,1]) (y:=[6,6,5]) part542y65
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,2,1]) (y:=[10,6,6,5]) P1
    part4321ya (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[10,6,6,6,5]) P2
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact5 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [9,7,6,6,5]) := by
  have P1 := pair (v:=[9,5,3,3,1]) (y:=[9,7,5]) part4422y75
    part51111y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,7,6,6,5]) P1
    part7221y66 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact6 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [8,7,7,6,5]) := by
  have P1 := pair (v:=[9,7,5,2,1,1]) (y:=[7,7,6,5]) part33321y75
    part6421y76 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,7,7,6,5]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact7 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [7,7,7,7,5]) := by
  have P1 := pair (v:=[9,7,5,3,2,2]) (y:=[7,7,7,7]) part6431y77
    part63221y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,7,7,7,5]) P1
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact8 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [9,6,6,6,6]) := by
  have P1 := pair (v:=[9,5,3,3,1]) (y:=[9,6,6]) part4422y66
    part51111y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,6,6,6,6]) P1
    part7221y66 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact9 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [8,7,6,6,6]) := by
  have P1 := single (v:=[6,5,3]) (y:=[8,6]) part321y6
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,2,1]) (y:=[8,7,6,6]) part432211y76
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,7,6,6,6]) P2
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact10 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [7,7,7,6,6]) := by
  have P1 := single (v:=[9,5,3,3]) (y:=[7,7,6]) part4111y7
    (relax part44221y76) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,7,7,6,6]) part72211y76
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact11 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [7,7,7,7,4,1]) := by
  have P1 := pair (v:=[9,7,5,3,3,1]) (y:=[7,7,7,7]) part532211y77
    part653y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1]) (y:=[7,7,7,7,4]) P1
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,7,7,7,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact12 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [9,6,6,6,5,1]) := by
  have P1 := single (v:=[3,3,3,3,2,1]) (y:=[9,6]) part321y6
    part333y9 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[9,7,5]) (y:=[9,6,6]) part321y6
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := single (v:=[9,7,5,3,2,1]) (y:=[9,6,6,6]) part321y6
    P2 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,6,6,6,5,1]) part321y51
    P3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact13 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [7,7,7,6,5,1]) := by
  have P1 := pair (v:=[9,5,3,3]) (y:=[7,7,6]) part44221y76
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1]) (y:=[7,7,7,6,5]) P1
    part7221y75 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,7,7,6,5,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact14 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [8,6,6,6,6,1]) := by
  have P1 := single (v:=[6,5,3]) (y:=[8,6]) part321y6
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,7,5,3,2,1]) (y:=[8,6,6,6]) part43221y66
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,3,2,2,1]) (y:=[8,6,6,6,6]) P2
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,6,6,6,6,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact15 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [7,7,6,6,6,1]) := by
  have P1 := pair (v:=[9,7,5,3,2]) (y:=[7,7,6,6]) part553y76
    (relax part432211y76) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1]) (y:=[7,7,6,6,6]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,7,6,6,6,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact16 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [7,7,7,7,3,2]) := by
  have P1 := single (v:=[9,7,5,3,2,2]) (y:=[7,7,7,7]) (relax part6431y77)
    part63221y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,7,7,7,3,2]) part311y32
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact17 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [7,7,7,6,4,2]) := by
  have P1 := single (v:=[9,7,5,2,1]) (y:=[7,7,6,4]) part533y74
    (relax part432211y76) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,7,7,6,4,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact18 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [11,5,5,5,5,2]) := by
  have P1 := pair (v:=[9,7,5,2]) (y:=[11,5,5,2]) part43221y552
    part4331yb (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[11,5,5,5,5,2]) P1
    part33211y55 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact19 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [10,6,5,5,5,2]) := by
  have P1 := pair (v:=[6,6,3,2,1]) (y:=[6,5,5,2]) part422y62
    part532y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,2,2]) (y:=[10,6,5,5,2]) P1
    part4321ya (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[10,6,5,5,5,2]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact20 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [9,7,5,5,5,2]) := by
  have P1 := pair (v:=[9,7,3,3,1]) (y:=[9,7,5,2]) part52211y92
    (relax part4422y75) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,7,5,5,5,2]) P1
    part5221y55 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact21 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [7,7,7,5,5,2]) := by
  have P1 := single (v:=[9,7,5,2,1]) (y:=[7,7,5,5]) part5331y75
    part43221y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,7,7,5,5,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact22 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [7,7,7,6,3,3]) := by
  have P1 := single (v:=[9,7,3,3,1]) (y:=[7,7,6,3]) part4222y73
    part54211y76 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,7,7,6,3,3]) part5221y73
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact23 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [7,7,7,5,4,3]) := by
  have P1 := single (v:=[9,7,3,3,1]) (y:=[7,7,5,4]) (relax part542y74)
    part422211y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,7,7,5,4,3]) part5221y73
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact24 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [7,7,6,6,4,3]) := by
  have P1 := pair (v:=[9,7,5]) (y:=[7,7,4,3]) part33211y73
    part3332y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,2,1]) (y:=[7,7,6,4,3]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,7,6,6,4,3]) P2
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact25 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [10,5,5,5,5,3]) := by
  have P1 := single (v:=[6,4,3,2]) (y:=[5,5,5]) part311y5
    part442y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,2,2]) (y:=[10,5,5,5,3]) part63211ya3
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[10,5,5,5,5,3]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact26 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [7,7,7,4,4,4]) := by
  have P1 := pair (v:=[9,7,2,2,1,1]) (y:=[7,7,4,4]) part6221y74
    part42221y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,7,7,4,4,4]) P1
    part533y74 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact27 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [9,5,5,5,5,4]) := by
  have P1 := pair (v:=[7,5,5,1,1]) (y:=[9,5,5]) part5311y55
    part333y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,1,1]) (y:=[9,5,5,5,5]) P1
    part3322y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,5,5,5,5,4]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact28 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [8,6,5,5,5,4]) := by
  have P1 := single (v:=[6,3,2]) (y:=[6,5]) part311y5
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[6,6,4,2,1,1]) (y:=[6,5,5,4]) part432y54
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,2,2]) (y:=[8,6,5,5,4]) P2
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,6,5,5,5,4]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact29 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [7,7,5,5,5,4]) := by
  have P1 := pair (v:=[9,7,5,3]) (y:=[7,7,5,5]) part44211y75
    part4332y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,3,1,1]) (y:=[7,7,5,5,5]) P1
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,7,5,5,5,4]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact30 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [7,6,6,5,5,4]) := by
  have P1 := pair (v:=[6,6,4,3,2,1]) (y:=[7,6,5,4]) part542y74
    part632y65 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,2,2]) (y:=[7,6,6,5,4]) P1
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,6,6,5,5,4]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact31 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [8,5,5,5,5,5]) := by
  have P1 := single (v:=[6,3,3,2,1]) (y:=[5,5,5]) part311y5
    part541y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,2,1,1]) (y:=[5,5,5,5,5]) part4321y55
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,5,5,5,5,5]) P2
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact32 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [7,6,5,5,5,5]) := by
  have P1 := pair (v:=[6,6,4,3,2,1]) (y:=[7,5,5,5]) part543y75
    part622y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,2,2]) (y:=[7,6,5,5,5]) P1
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,6,5,5,5,5]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact33 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [10,5,5,5,5,2,1]) := by
  have P1 := pair (v:=[6,6,3,2,1]) (y:=[5,5,5,2,1]) part422y521
    part532y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,2,2]) (y:=[10,5,5,5,2,1]) P1
    part4321ya (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[10,5,5,5,5,2,1]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact34 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [7,5,5,5,5,5,1]) := by
  have P1 := single (v:=[6,3,3,2,1]) (y:=[5,5,5]) part311y5
    part541y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,2,1,1]) (y:=[5,5,5,5,5]) part4321y55
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,5,5,5,5,5,1]) P2
    part332y71 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact35 : Both (rowsShape [9,7,5,3,3,2,2,1,1]) (columnShape [10,5,5,5,5,1,1,1]) := by
  have P1 := single (v:=[8,7,3,2]) (y:=[10,5,5]) part4222y55
    part4321ya (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,7,5,3,3,2,1,1]) (y:=[10,5,5,5,5]) part5311y55
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,3,3,2,2,1]) (y:=[10,5,5,5,5,1,1]) P2
    part2y11 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,3,3,2,2,1,1]) (y:=[10,5,5,5,5,1,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

#print axioms compact0

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree
