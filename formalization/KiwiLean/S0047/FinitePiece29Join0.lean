import KiwiLean.S0047.FinitePiece29Low
import KiwiLean.S0047.FinitePiece29Mid
import KiwiLean.S0047.FinitePiece29Upper

namespace KiwiLean.S0047.FiniteCore.Pieces.TwentyNine
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem relax {α μ : YoungDiagram} (H : Both α μ) : SomeSign α μ := ⟨true,H true⟩

theorem compact0 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,7,1]) := by
  have P1 := pair (v:=[8,6,5,3,3,2,1]) (y:=[7,7,7,7]) part73211y77
    part653y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,7,1]) P1
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact1 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,6,2]) := by
  have P1 := pair (v:=[8,6,5,3,1]) (y:=[7,7,7,2]) part3321y72
    part5441y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,6,2]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact2 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,8,7,3,3]) := by
  have P1 := pair (v:=[8,6,5,1,1]) (y:=[8,7,3,3]) part532y73
    part33311y83 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,8,7,3,3]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact3 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,8,6,4,3]) := by
  have P1 := pair (v:=[8,6,5,1,1]) (y:=[8,6,4,3]) part532y64
    part33311y83 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,8,6,4,3]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact4 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,7,7,4,3]) := by
  have P1 := pair (v:=[8,6,5,1,1]) (y:=[7,7,4,3]) part532y73
    part33311y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,7,7,4,3]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact5 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,8,5,5,3]) := by
  have P1 := pair (v:=[8,6,5,1,1]) (y:=[8,5,5,3]) part5311y55
    part3332y83 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,8,5,5,3]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact6 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,5,3]) := by
  have P1 := pair (v:=[8,5,3,3]) (y:=[7,7,5]) part4422y75
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,5,3]) P1
    part6211y73 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact7 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,6,6,6,3]) := by
  have P1 := single (v:=[6,5,3]) (y:=[8,6]) part321y6
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,1]) (y:=[8,6,6,6]) part53211y66
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,6,6,6,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact8 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,6,6,3]) := by
  have P1 := pair (v:=[8,5,3,3]) (y:=[7,6,6]) part4422y66
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,6,6,3]) P1
    part6211y73 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact9 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,8,5,4,4]) := by
  have P1 := pair (v:=[8,6,5,3,2]) (y:=[8,8,4,4]) part5331y84
    part5421y84 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,8,5,4,4]) P1
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact10 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,4,4]) := by
  have P1 := single (v:=[8,5,3,2]) (y:=[7,7,4]) part4111y7
    part4322y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,4,4]) part6311y74
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact11 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,6,6,5,4]) := by
  have P1 := pair (v:=[8,6,5,1,1]) (y:=[6,6,5,4]) part532y64
    part33311y65 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,6,6,5,4]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact12 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,6,5,4]) := by
  have P1 := single (v:=[8,5,3,2]) (y:=[7,6,5]) part4111y7
    part4322y65 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,6,5,4]) part6311y74
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact13 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,6,6,6,4]) := by
  have P1 := pair (v:=[8,6,5,3,1]) (y:=[7,6,6,4]) part44211y66
    part533y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,6,6,6,4]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact14 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [9,5,5,5,5]) := by
  have P1 := pair (v:=[8,6,5,3,2]) (y:=[9,5,5,5]) part54311y95
    part532y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[9,5,5,5,5]) P1
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact15 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,6,5,5,5]) := by
  have P1 := pair (v:=[8,6,5,1,1]) (y:=[6,5,5,5]) part5311y55
    part3332y65 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,6,5,5,5]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact16 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,5,5,5]) := by
  have P1 := pair (v:=[8,6,5,3,2]) (y:=[7,7,5,5]) part5331y75
    part5421y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,5,5,5]) P1
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact17 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,6,6,5,5]) := by
  have P1 := single (v:=[8,5,3,2]) (y:=[7,6,5]) part4111y7
    part4322y65 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,6,6,5,5]) part6311y65
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact18 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,6,1,1]) := by
  have P1 := pair (v:=[8,6,5,1,1]) (y:=[7,7,6,1]) part53311y76
    part332y71 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,6,1,1]) P1
    part332y71 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact19 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,5,2,1]) := by
  have P1 := pair (v:=[8,6,5,1,1]) (y:=[7,7,5,2]) part3321y72
    (relax part5331y75) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,5,2,1]) P1
    part332y71 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact20 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,4,3,1]) := by
  have P1 := pair (v:=[8,6,5,1,1]) (y:=[7,7,4,3]) part532y73
    part33311y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,4,3,1]) P1
    part332y71 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact21 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,6,6,6,3,1]) := by
  have P1 := pair (v:=[8,6,5,3]) (y:=[7,6,6,3]) part4321y73
    part4431y66 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1]) (y:=[7,6,6,6,3]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,6,6,6,3,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact22 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,6,6,5,4,1]) := by
  have P1 := pair (v:=[8,6,5,3]) (y:=[7,6,5,4]) part43211y65
    part443y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1]) (y:=[7,6,6,5,4]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,6,6,5,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact23 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,5,5,5,5,1]) := by
  have P1 := pair (v:=[8,6,5,1]) (y:=[5,5,5,5]) part4321y55
    part3331y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1]) (y:=[8,5,5,5,5]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,5,5,5,5,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact24 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,6,5,5,5,1]) := by
  have P1 := pair (v:=[8,6,5,1,1]) (y:=[6,5,5,5]) part5311y55
    part3332y65 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,6,5,5,5,1]) P1
    part332y71 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact25 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,8,7,2,2,2]) := by
  have P1 := single (v:=[8,6,5,1]) (y:=[8,8,2,2]) (relax part4321y82)
    part3331y82 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,8,7,2,2,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact26 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,8,6,3,2,2]) := by
  have P1 := single (v:=[5,4,3,1]) (y:=[8,3,2]) part21y3
    part433y82 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,1]) (y:=[8,8,3,2,2]) part4321y82
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,8,6,3,2,2]) P2
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact27 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,7,7,3,2,2]) := by
  have P1 := single (v:=[8,6,5,1]) (y:=[8,7,3,2]) (relax part4321y73)
    part3331y82 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,7,7,3,2,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact28 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,8,5,4,2,2]) := by
  have P1 := pair (v:=[6,5,4,1,1]) (y:=[8,5,4]) part531y54
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,2,1]) (y:=[8,8,5,4]) P1
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,8,5,4,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact29 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,4,2,2]) := by
  have P1 := single (v:=[8,6,5,1]) (y:=[7,7,4,2]) (relax part432y72)
    part33311y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,4,2,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact30 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,6,5,2,2]) := by
  have P1 := single (v:=[8,6,5,1]) (y:=[7,6,5,2]) (relax part432y72)
    part33311y65 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,6,5,2,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

#print axioms compact0

end
end KiwiLean.S0047.FiniteCore.Pieces.TwentyNine
