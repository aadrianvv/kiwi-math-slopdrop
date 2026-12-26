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

theorem compact27 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,7,7,3,2]) := by
  have P1 := pair (v:=[7,6,5,3,2]) (y:=[7,7,7,2]) part432y72
    part5531y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,1]) (y:=[8,7,7,7,2]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,7,7,3,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact28 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,8,4,4,2]) := by
  have P1 := single (v:=[4,4,4,2,1,1]) (y:=[8,4,4]) part44y44
    part4211y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[9,7,5,3]) (y:=[8,8,4,4]) part332y8
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,8,4,4,2]) part42211y82
    P2 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact29 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,7,5,4,2]) := by
  have P1 := single (v:=[6,6,4]) (y:=[8,8]) part332y8
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,5,5,4,2,2]) (y:=[8,8,7,2]) part4311y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,1,1]) (y:=[8,8,7,5,2]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,7,5,4,2]) P3
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact30 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,6,6,4,2]) := by
  have P1 := single (v:=[5,5,2]) (y:=[8,4]) part22y4
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[6,5,4,3,2]) (y:=[8,6,4,2]) part431y62
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,2,1]) (y:=[8,8,6,4,2]) P2
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,6,6,4,2]) P3
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact31 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,7,6,4,2]) := by
  have P1 := pair (v:=[7,5,5,3,2]) (y:=[7,7,6,2]) part4311y72
    (relax part553y76) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,1,1]) (y:=[8,7,7,6,2]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,7,6,4,2]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact32 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,7,7,7,4,2]) := by
  have P1 := single (v:=[7,4,3,2]) (y:=[7,7,2]) part4111y7
    (relax part432y72) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,1,1]) (y:=[7,7,7,7,2]) part55211y77
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,7,7,4,2]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact33 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,6,5,5,2]) := by
  have P1 := single (v:=[6,6,4]) (y:=[8,8]) part332y8
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[6,6,4,4,2,2]) (y:=[8,8,6,2]) part422y62
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,2,2]) (y:=[8,8,6,5,2]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,6,5,5,2]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact34 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,7,5,5,2]) := by
  have P1 := pair (v:=[6,6,4,3,2]) (y:=[7,7,5,2]) part432y72
    part552y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,2,2]) (y:=[8,7,7,5,2]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,7,5,5,2]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact35 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,6,6,5,2]) := by
  have P1 := single (v:=[6,4,2]) (y:=[6,6]) part321y6
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[6,6,4,2,1,1]) (y:=[8,6,6]) part332y8
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,2,2]) (y:=[8,7,6,6,2]) part432y72
    P2 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,6,6,5,2]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact36 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,7,7,6,5,2]) := by
  have P1 := single (v:=[9,7,5,2,2]) (y:=[7,7,6,5]) (relax part5331y75)
    part53221y76 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,7,6,5,2]) part4311y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact37 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,6,6,6,6,2]) := by
  have P1 := single (v:=[6,5,3]) (y:=[8,6]) part321y6
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[6,5,4,2,2,1]) (y:=[8,6,6]) part321y6
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,2,1]) (y:=[8,6,6,6,2]) part431y62
    P2 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,6,6,6,6,2]) P3
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact38 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,7,6,6,6,2]) := by
  have P1 := single (v:=[6,5,4,2,2]) (y:=[7,6,6]) part321y6
    (relax part553y76) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,2,1]) (y:=[7,7,6,6,2]) part4311y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,6,6,6,2]) P2
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact39 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,7,4,4,3]) := by
  have P1 := single (v:=[6,4,1,1]) (y:=[8,4]) part22y4
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[7,5,4,2,1,1]) (y:=[8,8,4]) part332y8
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,1,1]) (y:=[8,8,7,4,3]) part532y73
    P2 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,7,4,4,3]) P3
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact40 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,6,5,4,3]) := by
  have P1 := single (v:=[6,6,4]) (y:=[8,8]) part332y8
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[6,6,4,4,2,1]) (y:=[8,8,4,3]) part421y43
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,2,2]) (y:=[8,8,6,4,3]) P2
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,6,5,4,3]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact41 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,7,5,4,3]) := by
  have P1 := pair (v:=[6,6,4,3,2]) (y:=[7,7,4,3]) part532y73
    (relax part542y74) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,2,2]) (y:=[8,7,7,4,3]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,7,5,4,3]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact42 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,6,6,4,3]) := by
  have P1 := single (v:=[6,5,3]) (y:=[8,6]) part321y6
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,5,5,4,2,1]) (y:=[8,7,6,3]) part4411y73
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,1,1]) (y:=[8,7,6,6,3]) P2
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,6,6,4,3]) P3
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact43 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,7,7,6,4,3]) := by
  have P1 := single (v:=[7,4,3,2,1]) (y:=[7,7,3]) part4111y7
    (relax part532y73) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,1,1]) (y:=[7,7,7,6,3]) part5521y76
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,7,6,4,3]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact44 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,5,5,5,3]) := by
  have P1 := single (v:=[6,6,4]) (y:=[8,8]) part332y8
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,6,5,4,2,2]) (y:=[8,8,5,5]) part4321y55
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,1]) (y:=[8,8,5,5,5]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,5,5,5,3]) P3
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact45 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,6,5,5,3]) := by
  have P1 := pair (v:=[6,5,4,3,2]) (y:=[7,5,5,3]) part532y73
    part541y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,2,1]) (y:=[8,7,5,5,3]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,6,5,5,3]) P2
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact46 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,7,7,5,5,3]) := by
  have P1 := single (v:=[9,7,5,3]) (y:=[7,7,5,5]) part44211y75
    (relax part4332y75) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,7,5,5,3]) part42211y73
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact47 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,6,6,6,5,3]) := by
  have P1 := single (v:=[6,5,3]) (y:=[8,6]) part321y6
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[6,5,4,2,2,1]) (y:=[8,6,6]) part321y6
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,2,1]) (y:=[8,6,6,5,3]) part431y53
    P2 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,6,6,6,5,3]) P3
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact48 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,7,6,6,5,3]) := by
  have P1 := single (v:=[6,5,3,2,2]) (y:=[7,6,5]) part321y6
    part552y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,2,1]) (y:=[7,7,6,5,3]) part4411y73
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,6,6,5,3]) P2
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact49 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,6,6,6,6,3]) := by
  have P1 := single (v:=[6,4,2]) (y:=[6,6]) part321y6
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[6,5,3,2,1,1]) (y:=[6,6,6]) part321y6
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,2,1]) (y:=[7,6,6,6,3]) part442y73
    P2 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,6,6,6,6,3]) P3
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact50 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,6,4,4,4]) := by
  have P1 := single (v:=[6,4,1,1]) (y:=[8,4]) part22y4
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[7,5,4,2,1,1]) (y:=[8,8,4]) part332y8
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,1,1]) (y:=[8,8,6,4,4]) part532y64
    P2 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,6,4,4,4]) P3
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact51 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,7,4,4,4]) := by
  have P1 := pair (v:=[7,5,5,3,2]) (y:=[7,7,4,4]) part5411y74
    part533y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,1,1]) (y:=[8,7,7,4,4]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,7,4,4,4]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact52 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,5,5,4,4]) := by
  have P1 := single (v:=[6,6,4]) (y:=[8,8]) part332y8
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,5,5,4,2,2]) (y:=[8,8,5,4]) part4311y54
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,1,1]) (y:=[8,8,5,5,4]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,5,5,4,4]) P3
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact53 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,6,5,4,4]) := by
  have P1 := single (v:=[6,4,3]) (y:=[8,5]) part311y5
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,5,5,4,2,1]) (y:=[8,7,5,4]) part5411y74
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,1,1]) (y:=[8,7,6,5,4]) P2
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,6,5,4,4]) P3
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

#print axioms compact27
end
end KiwiLean.S0047.FiniteCore.Pieces
