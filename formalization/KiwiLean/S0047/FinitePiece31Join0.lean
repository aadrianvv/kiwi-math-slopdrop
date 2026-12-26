import KiwiLean.S0047.FinitePiece31Low
import KiwiLean.S0047.FinitePiece31Mid
import KiwiLean.S0047.FinitePiece31Upper

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem relax {α μ : YoungDiagram} (H : Both α μ) : SomeSign α μ := ⟨true,H true⟩

theorem compact0 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,8,8,7]) := by
  have P1 := pair (v:=[9,6,5,1,1,1]) (y:=[8,8,7]) part633111y87
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,8,8,7]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact1 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,8,8,6,1]) := by
  have P1 := pair (v:=[9,6,5,1,1]) (y:=[8,8,6]) part533111y86
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1]) (y:=[8,8,8,6]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,8,8,6,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact2 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,8,7,7,1]) := by
  have P1 := pair (v:=[9,6,5,1,1]) (y:=[8,7,7]) part533111y77
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1]) (y:=[8,8,7,7]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,8,7,7,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact3 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,8,8,5,2]) := by
  have P1 := pair (v:=[9,6,5,1,1,1]) (y:=[8,8,5,2]) part63211y85
    part3331y82 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,8,8,5,2]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact4 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,8,7,6,2]) := by
  have P1 := pair (v:=[9,6,5,1,1,1]) (y:=[8,7,6,2]) part63211y76
    part3331y82 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,8,7,6,2]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact5 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,7,7,7,2]) := by
  have P1 := pair (v:=[9,6,5,1,1,1]) (y:=[7,7,7,2]) part3321y72
    part63311y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,7,7,7,2]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact6 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,9,7,3,3]) := by
  have P1 := pair (v:=[9,5,3,3,1]) (y:=[9,9,3]) part4422y93
    part51111y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,9,7,3,3]) P1
    part6211y73 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact7 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,8,8,3,3]) := by
  have P1 := pair (v:=[9,5,3,2,1]) (y:=[9,8,3]) part4322y83
    part51111y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,8,8,3,3]) P1
    part6311y83 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact8 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,9,6,4,3]) := by
  have P1 := pair (v:=[9,5,3,3,1]) (y:=[9,9,3]) part4422y93
    part51111y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,9,6,4,3]) P1
    part6211y64 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact9 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,8,7,4,3]) := by
  have P1 := pair (v:=[7,5,5,1,1,1]) (y:=[9,7,4]) part6311y74
    part333y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,1,1]) (y:=[9,8,7,4]) P1
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,8,7,4,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact10 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,8,8,4,3]) := by
  have P1 := single (v:=[7,5,3,1]) (y:=[8,8]) part332y8
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,1,1]) (y:=[8,8,8,4]) part53211y84
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,8,8,4,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact11 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,9,5,5,3]) := by
  have P1 := pair (v:=[9,5,3,3,1]) (y:=[9,9,3]) part4422y93
    part51111y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,9,5,5,3]) P1
    part6211y55 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact12 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,7,7,5,3]) := by
  have P1 := pair (v:=[9,5,3,3,1]) (y:=[9,7,5]) part4422y75
    part51111y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,7,7,5,3]) P1
    part6211y73 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact13 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,8,7,5,3]) := by
  have P1 := single (v:=[7,5,3,1]) (y:=[8,8]) part332y8
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,1,1]) (y:=[8,8,7,5]) part53211y75
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,8,7,5,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact14 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,7,7,6,3]) := by
  have P1 := pair (v:=[9,6,5,1,1,1]) (y:=[7,7,6,3]) part3331y73
    (relax part63211y76) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,7,7,6,3]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact15 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,7,7,3]) := by
  have P1 := pair (v:=[9,6,5,3,3,1,1]) (y:=[7,7,7,7]) part55211y77
    part7331y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,7,7,3]) P1
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact16 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,9,5,4,4]) := by
  have P1 := pair (v:=[9,6,5,3,2,1]) (y:=[9,9,4,4]) part6331y94
    part54211y94 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,9,5,4,4]) P1
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact17 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,7,7,4,4]) := by
  have P1 := single (v:=[9,5,3,2,1]) (y:=[9,7,4]) part51111y9
    part4322y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,7,7,4,4]) part6311y74
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact18 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,8,7,4,4]) := by
  have P1 := pair (v:=[9,6,5,1,1,1]) (y:=[8,7,4,4]) part6311y74
    part33321y84 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,8,7,4,4]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact19 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,7,7,5,4]) := by
  have P1 := pair (v:=[9,6,5,1,1,1]) (y:=[7,7,5,4]) part6311y74
    part33321y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,7,7,5,4]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact20 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,6,6,6,4]) := by
  have P1 := pair (v:=[9,5,3,3,1]) (y:=[9,6,6]) part4422y66
    part51111y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,6,6,6,4]) P1
    part6211y64 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact21 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,7,6,6,4]) := by
  have P1 := pair (v:=[9,6,5,1,1,1]) (y:=[7,6,6,4]) part6311y74
    part33321y66 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,7,6,6,4]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact22 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,7,6,4]) := by
  have P1 := single (v:=[9,5,3,2,1]) (y:=[7,7,6]) part4111y7
    part53221y76 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,7,6,4]) part6311y74
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact23 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [11,5,5,5,5]) := by
  have P1 := pair (v:=[9,6,5,3,2,1]) (y:=[11,5,5,5]) part65211y555
    part4331yb (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[11,5,5,5,5]) P1
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact24 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [10,6,5,5,5]) := by
  have P1 := pair (v:=[9,5,3,3,1]) (y:=[10,6,5]) part4421y65
    part52111ya (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[10,6,5,5,5]) P1
    part6211y55 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact25 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,7,5,5,5]) := by
  have P1 := pair (v:=[9,5,3,3,1]) (y:=[9,7,5]) part4422y75
    part51111y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,7,5,5,5]) P1
    part6211y55 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact26 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,8,5,5,5]) := by
  have P1 := pair (v:=[9,6,5,3,2,1]) (y:=[8,8,5,5]) part6331y85
    part54211y85 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,8,5,5,5]) P1
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact27 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,6,6,5,5]) := by
  have P1 := single (v:=[9,5,3,2,1]) (y:=[9,6,5]) part51111y9
    part4322y65 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,6,6,5,5]) part6311y65
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact28 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,7,6,5,5]) := by
  have P1 := single (v:=[6,5,3]) (y:=[8,6]) part321y6
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,2,1]) (y:=[8,7,6,5]) part432111y75
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,7,6,5,5]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact29 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,7,5,5]) := by
  have P1 := single (v:=[9,5,3,2]) (y:=[7,7,5]) part4111y7
    part43221y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,7,5,5]) part63111y75
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact30 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,6,6,6,5]) := by
  have P1 := single (v:=[6,5,3]) (y:=[8,6]) part321y6
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,2,1]) (y:=[8,6,6,6]) part432111y66
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,6,6,6,5]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact31 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,6,6,5]) := by
  have P1 := single (v:=[9,5,3,2]) (y:=[7,7,5]) part4111y7
    part43221y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,6,6,5]) part63111y66
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact32 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,6,6,6,6]) := by
  have P1 := single (v:=[9,5,3,2]) (y:=[7,6,6]) part4111y7
    part43221y66 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,6,6,6,6]) part63111y66
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact33 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,8,8,4,2,1]) := by
  have P1 := pair (v:=[9,6,5,1,1]) (y:=[8,8,4,2]) part5311y82
    part33321y84 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1]) (y:=[8,8,8,4,2]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,8,8,4,2,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact34 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,7,7,2,1]) := by
  have P1 := single (v:=[9,6,5,1]) (y:=[7,7,7]) part4111y7
    part33332y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1]) (y:=[7,7,7,7,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,7,7,2,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact35 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,8,8,3,3,1]) := by
  have P1 := single (v:=[7,5,3,1]) (y:=[8,8]) part332y8
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,1,1]) (y:=[8,8,8,3]) part5321y83
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1]) (y:=[8,8,8,3,3]) P2
    part21y3 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,8,8,3,3,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact36 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,7,7,5,3,1]) := by
  have P1 := pair (v:=[9,6,5,1,1]) (y:=[7,7,5,3]) part5311y73
    part33321y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1]) (y:=[8,7,7,5,3]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,7,7,5,3,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

#print axioms compact0

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne
