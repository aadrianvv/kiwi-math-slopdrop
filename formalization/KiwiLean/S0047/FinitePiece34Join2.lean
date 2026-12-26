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

theorem compact54 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,7,7,5,4,4]) := by
  have P1 := single (v:=[9,7,3,2,1,1]) (y:=[7,7,5,4]) (relax part4322y74)
    (relax part62211y75) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,7,5,4,4]) part542y74
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact55 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,6,6,6,4,4]) := by
  have P1 := single (v:=[3,3,3,2,2,1]) (y:=[8,6]) part321y6
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[9,7,4]) (y:=[8,6,6]) part321y6
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,1,1]) (y:=[8,6,6,6,4]) part5311y64
    P2 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,6,6,6,4,4]) P3
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact56 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,7,6,6,4,4]) := by
  have P1 := single (v:=[6,5,4,1,1]) (y:=[7,6,4]) part321y6
    part533y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,2,1]) (y:=[7,7,6,4,4]) part4322y74
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,6,6,4,4]) P2
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact57 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,5,5,5,4]) := by
  have P1 := pair (v:=[6,6,4,3,2]) (y:=[7,5,5,4]) part542y74
    part532y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,2,2]) (y:=[8,7,5,5,4]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,5,5,5,4]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact58 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,6,6,5,5,4]) := by
  have P1 := single (v:=[6,4,2]) (y:=[6,6]) part321y6
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[6,6,4,2,1,1]) (y:=[8,6,6]) part332y8
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,2,2]) (y:=[8,6,6,5,4]) part432y54
    P2 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,6,6,5,5,4]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact59 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,7,6,5,5,4]) := by
  have P1 := pair (v:=[7,5,5,4,2,1]) (y:=[7,7,5,5]) part543y75
    part6411y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,1,1]) (y:=[7,7,6,5,5]) P1
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,6,5,5,4]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact60 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,6,6,6,5,4]) := by
  have P1 := single (v:=[6,4,2]) (y:=[6,6]) part321y6
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[6,6,4,4,2,1]) (y:=[7,6,6,4]) part542y74
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,2,2]) (y:=[7,6,6,6,4]) P2
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,6,6,6,5,4]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact61 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,6,5,5,5,5]) := by
  have P1 := single (v:=[6,5,4,2,1]) (y:=[8,5,5]) part332y8
    part541y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,2,1]) (y:=[8,5,5,5,5]) part4321y55
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,6,5,5,5,5]) P2
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact62 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,7,5,5,5,5]) := by
  have P1 := single (v:=[6,4,4,2,1]) (y:=[7,5,5]) part311y5
    (relax part543y75) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,2,2]) (y:=[7,7,5,5,5]) part6321y75
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,5,5,5,5]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact63 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,6,6,5,5,5]) := by
  have P1 := single (v:=[6,4,4,3]) (y:=[6,6,5]) part311y5
    part444y66 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,2,2]) (y:=[7,6,6,5,5]) part62211y75
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,6,6,5,5,5]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact64 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,8,7,1,1,1]) := by
  have P1 := single (v:=[7,5,3,1]) (y:=[8,8]) part332y8
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,7,5,4,3,2,2,1]) (y:=[8,8,8,7]) part7422y87
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2]) (y:=[8,8,8,7,1]) P2
    part1y1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,8,8,7,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,8,7,1,1,1]) P4
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact65 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,8,6,2,1,1]) := by
  have P1 := pair (v:=[7,7,5,3,2]) (y:=[8,8,6,2]) part5522y86
    part433y82 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2]) (y:=[8,8,8,6,2]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,8,8,6,2,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,8,6,2,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact66 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,7,7,2,1,1]) := by
  have P1 := pair (v:=[7,7,5,3,2]) (y:=[8,7,7,2]) part5522y77
    part433y82 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2]) (y:=[8,8,7,7,2]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,8,7,7,2,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,7,7,2,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact67 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,8,5,3,1,1]) := by
  have P1 := single (v:=[6,6,4]) (y:=[8,8]) part332y8
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,6,5,4,2,2]) (y:=[8,8,8,1,1]) part4321y811
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,1]) (y:=[8,8,8,5,1,1]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,8,5,3,1,1]) P3
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact68 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,7,6,3,1,1]) := by
  have P1 := pair (v:=[7,7,5,3,2]) (y:=[8,7,6,3]) part5422y76
    part533y83 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2]) (y:=[8,8,7,6,3]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,8,7,6,3,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,7,6,3,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact69 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,7,7,3,1,1]) := by
  have P1 := pair (v:=[7,7,5,3,2]) (y:=[7,7,7,3]) part532y73
    part5432y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2]) (y:=[8,7,7,7,3]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,7,7,7,3,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,7,7,3,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact70 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,8,4,4,1,1]) := by
  have P1 := pair (v:=[7,7,5,3,2]) (y:=[8,8,4,4]) part4332y84
    part552y84 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2]) (y:=[8,8,8,4,4]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,8,8,4,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,8,4,4,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact71 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,7,5,4,1,1]) := by
  have P1 := single (v:=[6,6,4]) (y:=[8,8]) part332y8
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[6,6,4,4,2,1,1]) (y:=[8,8,7,1]) part4211y71
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,2,2]) (y:=[8,8,7,4,1,1]) P2
    part32y41 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,7,5,4,1,1]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact72 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,6,6,4,1,1]) := by
  have P1 := single (v:=[6,5,4,2,1]) (y:=[8,6,4]) part332y8
    part541y64 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,2,1]) (y:=[8,8,6,4,1,1]) part4321y811
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,6,6,4,1,1]) P2
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact73 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,7,6,4,1,1]) := by
  have P1 := pair (v:=[7,7,5,3,2]) (y:=[7,7,6,4]) part5422y76
    part533y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2]) (y:=[8,7,7,6,4]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,7,7,6,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,7,6,4,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact74 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,7,7,7,4,1,1]) := by
  have P1 := pair (v:=[9,7,5,4,3]) (y:=[7,7,7,7]) part54221y77
    part5531y77 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2]) (y:=[7,7,7,7,4]) P1
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[7,7,7,7,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,7,7,4,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact75 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,8,6,5,5,1,1]) := by
  have P1 := single (v:=[6,6,4]) (y:=[8,8]) part332y8
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[6,6,4,4,2,1]) (y:=[8,8,6,1]) part421y61
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,2,2]) (y:=[8,8,6,5,1,1]) part321y51
    P2 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,6,5,5,1,1]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact76 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,7,5,5,1,1]) := by
  have P1 := pair (v:=[7,7,5,3,2]) (y:=[7,7,5,5]) part4332y75
    part552y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2]) (y:=[8,7,7,5,5]) P1
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,7,7,5,5,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,7,5,5,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact77 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,7,6,6,5,1,1]) := by
  have P1 := single (v:=[6,4,2]) (y:=[6,6]) part321y6
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[6,6,4,2,1,1]) (y:=[8,6,6]) part332y8
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,2,2]) (y:=[8,7,6,6,1,1]) part432y711
    P2 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,6,6,5,1,1]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact78 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,7,7,6,5,1,1]) := by
  have P1 := pair (v:=[8,5,4,3]) (y:=[7,7,6]) part4432y76
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,7,5,4,3,2,2,1]) (y:=[7,7,7,6,5]) P1
    part7221y75 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[7,7,7,6,5,1]) P2
    part1y1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,7,6,5,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact79 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [8,6,6,6,6,1,1]) := by
  have P1 := single (v:=[6,5,3]) (y:=[8,6]) part321y6
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,7,5,4,2,1]) (y:=[8,6,6,6]) part4422y66
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2]) (y:=[8,6,6,6,6]) P2
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[8,6,6,6,6,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,6,6,6,6,1,1]) P4
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact80 : Both (rowsShape [9,7,5,4,3,2,2,1,1]) (columnShape [7,7,6,6,6,1,1]) := by
  have P1 := pair (v:=[7,7,5,4,2,1]) (y:=[7,7,6,6]) part5422y76
    part643y76 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,4,3,2,2]) (y:=[7,7,6,6,6]) P1
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,7,5,4,3,2,2,1]) (y:=[7,7,6,6,6,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,6,6,6,1,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

#print axioms compact54
end
end KiwiLean.S0047.FiniteCore.Pieces
