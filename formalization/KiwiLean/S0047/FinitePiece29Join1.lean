import KiwiLean.S0047.FinitePiece29Low
import KiwiLean.S0047.FinitePiece29Mid
import KiwiLean.S0047.FinitePiece29Upper

namespace KiwiLean.S0047.FiniteCore.Pieces.TwentyNine
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem relax {α μ : YoungDiagram} (H : Both α μ) : SomeSign α μ := ⟨true,H true⟩

theorem compact31 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,8,5,3,3,2]) := by
  have P1 := single (v:=[5,5,3,1]) (y:=[8,3,3]) part42y33
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,2]) (y:=[8,8,3,3,2]) part4321y82
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,8,5,3,3,2]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact32 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,3,3,2]) := by
  have P1 := single (v:=[8,6,5,1]) (y:=[7,7,3,3]) (relax part4321y73)
    part3331y73 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,3,3,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact33 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,8,4,4,3,2]) := by
  have P1 := single (v:=[5,4,2]) (y:=[8,3]) part21y3
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,3,3,1]) (y:=[8,8,3,2]) part42211y82
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,8,4,4,3,2]) P2
    part521y44 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact34 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,6,4,3,2]) := by
  have P1 := single (v:=[8,6,5,1]) (y:=[7,6,4,3]) part4321y64
    part3331y73 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,6,4,3,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact35 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,5,5,3,2]) := by
  have P1 := single (v:=[8,6,5,1]) (y:=[7,5,5,3]) (relax part4321y55)
    part3331y73 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,5,5,3,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact36 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,5,4,4,2]) := by
  have P1 := single (v:=[5,5,3,2]) (y:=[7,4,4]) part22y4
    part443y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,2]) (y:=[7,7,4,4,2]) part4311y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,5,4,4,2]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact37 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,5,5,5,5,2]) := by
  have P1 := single (v:=[8,6,5,1]) (y:=[5,5,5,5]) (relax part4321y55)
    part3331y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,5,5,5,5,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact38 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,8,4,3,3,3]) := by
  have P1 := pair (v:=[6,5,2,1,1]) (y:=[8,4,3]) part5321y83
    part22y4 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,1]) (y:=[8,8,4,3,3]) P1
    part533y83 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,8,4,3,3,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact39 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,6,6,3,3,3]) := by
  have P1 := single (v:=[6,5,3,1]) (y:=[6,6,3]) part321y6
    part432y63 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,1]) (y:=[8,6,6,3,3]) part5321y83
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,6,6,3,3,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact40 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,6,3,3,3]) := by
  have P1 := single (v:=[6,5,3,1,1]) (y:=[7,6,3]) part321y6
    (relax part532y73) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,1]) (y:=[7,7,6,3,3]) part532y73
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,6,3,3,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact41 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,5,4,3,3]) := by
  have P1 := single (v:=[5,5,2,1,1]) (y:=[7,4,3]) part22y4
    (relax part532y73) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,2]) (y:=[7,7,4,3,3]) part433y73
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,5,4,3,3]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact42 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,6,6,4,3,3]) := by
  have P1 := pair (v:=[6,5,5,3,1]) (y:=[7,6,4,3]) part433y73
    part541y64 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,1]) (y:=[7,6,6,4,3]) P1
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,6,6,4,3,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact43 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,5,5,5,3,3]) := by
  have P1 := single (v:=[5,5,3,1]) (y:=[8,3,3]) part42y33
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,2]) (y:=[8,5,5,3,3]) part4321y55
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,5,5,5,3,3]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact44 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,4,4,4,3]) := by
  have P1 := pair (v:=[6,5,2,1,1]) (y:=[7,4,4]) part5321y74
    part22y4 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,1]) (y:=[7,7,4,4,4]) P1
    part533y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,4,4,4,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact45 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [8,5,4,4,4,4]) := by
  have P1 := single (v:=[4,4,4,2,1,1]) (y:=[8,4,4]) part44y44
    part4211y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[8,6,3,3]) (y:=[8,4,4,4]) part22y4
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[8,5,4,4,4,4]) part5211y54
    P2 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact46 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,5,1,1,1]) := by
  have P1 := pair (v:=[8,6,5,1]) (y:=[7,7,5,1]) part43311y75
    part332y71 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1]) (y:=[7,7,7,5,1,1]) P1
    part332y71 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,5,1,1,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact47 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,4,2,1,1]) := by
  have P1 := pair (v:=[8,6,5,1]) (y:=[7,7,4,2]) part432y72
    part33311y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1]) (y:=[7,7,7,4,2,1]) P1
    part332y71 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,4,2,1,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact48 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,3,3,1,1]) := by
  have P1 := pair (v:=[8,6,5,1]) (y:=[7,7,3,3]) part4321y73
    part3331y73 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1]) (y:=[7,7,7,3,3,1]) P1
    part332y71 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,3,3,1,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact49 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,5,5,5,5,1,1]) := by
  have P1 := pair (v:=[8,6,5,1]) (y:=[5,5,5,5]) part4321y55
    part3331y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1]) (y:=[7,5,5,5,5,1]) P1
    part332y71 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,5,5,5,5,1,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact50 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,3,2,2,1]) := by
  have P1 := single (v:=[8,6,5]) (y:=[7,7,3,2]) (relax part3321y72)
    part3331y73 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1]) (y:=[7,7,7,3,2,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,3,2,2,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact51 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,6,6,3,3,3,1]) := by
  have P1 := single (v:=[5,4,3,3]) (y:=[6,3,3,3]) part42y33
    part441y63 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,1]) (y:=[7,6,3,3,3,1]) part4211y71
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,6,6,3,3,3,1]) P2
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact52 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,2,2,2,2]) := by
  have P1 := single (v:=[8,6,5,1]) (y:=[7,7,2,2,2]) (relax part432y72)
    part33311y722 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,2,2,2,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact53 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,6,3,2,2,2]) := by
  have P1 := single (v:=[6,5,5,1]) (y:=[7,6,2,2]) part431y62
    part333y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,1]) (y:=[7,7,6,2,2,2]) part3321y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,6,3,2,2,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact54 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,5,4,2,2,2]) := by
  have P1 := single (v:=[6,4,3,1]) (y:=[7,5,2]) part311y5
    (relax part432y72) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,2,1]) (y:=[7,7,5,4,2]) part5321y74
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,5,4,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact55 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,5,3,3,2,2]) := by
  have P1 := single (v:=[6,5,5,1]) (y:=[7,5,3,2]) part431y53
    part333y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,1]) (y:=[7,7,5,3,2,2]) part3321y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,5,3,3,2,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact56 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,4,1,1,1,1]) := by
  have P1 := pair (v:=[7,6,5,1]) (y:=[7,7,4,1]) part4331y74
    part332y71 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,6,5,3,3,2,1]) (y:=[7,7,7,4,1,1]) P1
    part332y71 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1]) (y:=[7,7,7,4,1,1,1]) P2
    part1y1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,4,1,1,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact57 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,3,2,1,1,1]) := by
  have P1 := pair (v:=[8,6,5]) (y:=[7,7,3,2]) part3321y72
    part3331y73 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2]) (y:=[7,7,7,3,2,1]) P1
    part332y71 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1]) (y:=[7,7,7,3,2,1,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,3,2,1,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact58 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,2,2,2,1,1]) := by
  have P1 := single (v:=[6,6,5,1]) (y:=[7,7,2,2]) (relax part432y72)
    part333y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,3,2]) (y:=[7,7,7,2,2,2]) part3321y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1]) (y:=[7,7,7,2,2,2,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,2,2,2,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact59 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,5,2,2,2,2,2]) := by
  have P1 := single (v:=[6,5,4,1]) (y:=[7,5,2,2]) part421y52
    part333y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,2,1]) (y:=[7,7,5,2,2,2]) part3321y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,5,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact60 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,3,1,1,1,1,1]) := by
  have P1 := pair (v:=[6,6,5,1]) (y:=[7,7,3,1]) part433y73
    part332y71 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[6,6,5,3,3,2,1]) (y:=[7,7,7,3,1,1]) P1
    part332y71 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2]) (y:=[7,7,7,3,1,1,1]) P2
    part1y1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[8,6,5,3,3,2,1]) (y:=[7,7,7,3,1,1,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,3,1,1,1,1,1]) P4
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact61 : Both (rowsShape [8,6,5,3,3,2,1,1]) (columnShape [7,7,7,2,2,1,1,1,1]) := by
  have P1 := pair (v:=[6,6,5,1]) (y:=[7,7,2,2]) part432y72
    part333y72 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[6,6,5,3,3,2,1]) (y:=[7,7,7,2,2,1]) P1
    part332y71 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[8,6,5,3,3,2]) (y:=[7,7,7,2,2,1,1]) P2
    part1y1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[8,6,5,3,3,2,1]) (y:=[7,7,7,2,2,1,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[8,6,5,3,3,2,1,1]) (y:=[7,7,7,2,2,1,1,1,1]) P4
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

#print axioms compact31

end
end KiwiLean.S0047.FiniteCore.Pieces.TwentyNine
