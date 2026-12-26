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

theorem compact37 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [11,5,5,5,5,4]) := by
  have P1 := pair (v:=[8,5,5,2,1]) (y:=[11,5,5]) part5311y55
    part4331yb (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[11,5,5,5,5]) P1
    part33211y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[11,5,5,5,5,4]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact38 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [9,7,5,5,5,4]) := by
  have P1 := single (v:=[6,2,2]) (y:=[5,5]) part311y5
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[6,3,3,3,2,2]) (y:=[9,5,5]) part333y9
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := single (v:=[10,7,5,2,1,1]) (y:=[9,7,5,5]) part4111y7
    P2 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,7,5,5,5,4]) part3321y54
    P3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact39 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,5,5,5,4]) := by
  have P1 := pair (v:=[7,4,2,1]) (y:=[5,5,4]) part4221y54
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,6,4,2,1,1,1]) (y:=[8,5,5,4]) P1
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,2,1]) (y:=[8,8,5,5,4]) P2
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,5,5,5,4]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact40 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [7,7,7,5,5,4]) := by
  have P1 := single (v:=[8,5,2,2,1,1]) (y:=[7,7,5]) part4111y7
    part6222y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[7,7,7,5,5]) part5331y75
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,7,7,5,5,4]) P2
    part22y4 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact41 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [10,5,5,5,5,5]) := by
  have P1 := single (v:=[7,6,3,2,1,1]) (y:=[10,5,5]) part4321ya
    part622y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,2,2,1]) (y:=[10,5,5,5,5]) part4321y55
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[10,5,5,5,5,5]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact42 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [9,6,5,5,5,5]) := by
  have P1 := pair (v:=[7,6,4,1,1,1]) (y:=[9,6,5]) part6221y65
    part333y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,2,2,1]) (y:=[9,6,5,5,5]) P1
    part3322y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,6,5,5,5,5]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact43 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,7,5,5,5,5]) := by
  have P1 := single (v:=[7,3,3,3,1]) (y:=[7,5,5]) part4111y7
    part541y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,2,1,1,1]) (y:=[7,5,5,5,5]) part42211y55
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,7,5,5,5,5]) P2
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact44 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [7,7,6,5,5,5]) := by
  have P1 := pair (v:=[10,7,5,2]) (y:=[7,7,5,5]) part33321y75
    part44211y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,2,2,1]) (y:=[7,7,6,5,5]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,7,6,5,5,5]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact45 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,8,6,2,2,1]) := by
  have P1 := pair (v:=[7,5,4,1,1]) (y:=[8,8,2]) part5311y82
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,2,1,1]) (y:=[8,8,8,2]) P1
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,1,1]) (y:=[8,8,8,6,2]) P2
    part321y6 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,8,6,2,2,1]) P3
    part21y21 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact46 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [12,5,5,5,5,2,1]) := by
  have P1 := single (v:=[7,6,3,3]) (y:=[12,5,2]) (relax part421y52)
    part4422yc (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,2,2,1]) (y:=[12,5,5,5,2]) part42211y55
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[12,5,5,5,5,2]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[12,5,5,5,5,2,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact47 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [10,7,5,5,5,2,1]) := by
  have P1 := pair (v:=[6,6,3,2,1,1]) (y:=[7,5,5,2]) part432y72
    part622y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,2,2]) (y:=[10,7,5,5,2]) P1
    part4321ya (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[10,7,5,5,5,2]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[10,7,5,5,5,2,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact48 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [9,5,5,5,5,5,1]) := by
  have P1 := pair (v:=[7,4,3,1]) (y:=[9,5,1]) part4321y91
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,6,4,3,2,2,1]) (y:=[9,5,5,5,1]) P1
    part622y55 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,2,1]) (y:=[9,5,5,5,5,1]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,5,5,5,5,5,1]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact49 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [7,7,5,5,5,5,1]) := by
  have P1 := single (v:=[7,3,3,3,1]) (y:=[7,5,5]) part4111y7
    part541y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,2,1,1,1]) (y:=[7,5,5,5,5]) part42211y55
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,7,5,5,5,5,1]) P2
    part332y71 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact50 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [9,9,9,2,2,2,2]) := by
  have P1 := single (v:=[10,7,3,2,1,1]) (y:=[9,9,2,2,2]) part4322y92
    part622111y922 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,9,9,2,2,2,2]) part5321y92
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact51 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,8,4,3,2,2]) := by
  have P1 := single (v:=[3,3,3,3,2,2]) (y:=[8,8]) part332y8
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,1]) (y:=[8,8,4,3]) part4111y43
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,1]) (y:=[8,8,8,4,3]) P2
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,8,4,3,2,2]) P3
    part211y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact52 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,5,5,5,5,5,2]) := by
  have P1 := pair (v:=[7,6,4,1]) (y:=[8,5,5]) part4321y55
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,6,4,3,2,2,1]) (y:=[8,5,5,5,2]) P1
    part322y52 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,2,1]) (y:=[8,5,5,5,5,2]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,5,5,5,5,5,2]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact53 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [7,6,5,5,5,5,2]) := by
  have P1 := pair (v:=[7,6,4,2]) (y:=[7,5,5,2]) part432y72
    (relax part4321y55) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,6,4,3,2,2,1]) (y:=[7,6,5,5,2]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,2,1]) (y:=[7,6,5,5,5,2]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,6,5,5,5,5,2]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact54 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [7,5,5,5,5,5,3]) := by
  have P1 := single (v:=[7,2,2,1]) (y:=[7,5]) part311y5
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,3,2,1,1,1]) (y:=[7,5,5,5]) part4321y55
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,1,1]) (y:=[7,5,5,5,5,5]) P2
    part532y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,5,5,5,5,5,3]) P3
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact55 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [7,5,5,5,5,5,2,1]) := by
  have P1 := pair (v:=[6,4,3,1]) (y:=[7,5,2]) part432y72
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[6,6,4,3,2,2,1]) (y:=[7,5,5,5,2]) P1
    part622y55 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,2]) (y:=[7,5,5,5,5,2]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[7,5,5,5,5,5,2]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,5,5,5,5,5,2,1]) P4
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact56 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [9,9,7,2,2,2,2,2]) := by
  have P1 := single (v:=[8,5,5,1,1]) (y:=[9,9,2]) part333y9
    (relax part53111y92) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[9,9,7,2,2,2]) part33221y722
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,9,7,2,2,2,2,2]) P2
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact57 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,8,2,2,2,2,2,1]) := by
  have P1 := pair (v:=[7,4,2,1]) (y:=[8,2,2,2]) part321y222
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,6,4,2,1,1,1]) (y:=[8,8,2,2,2]) P1
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,2,1]) (y:=[8,8,8,2,2,2]) P2
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[8,8,8,2,2,2,2,2]) P3
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,8,2,2,2,2,2,1]) P4
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact58 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [9,9,5,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[8,5,5,1,1]) (y:=[9,9,2]) part53111y92
    part333y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,5,5,3,3,1,1,1]) (y:=[9,9,5,2,2]) P1
    part331y52 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[9,9,5,2,2,2,2]) P2
    part22y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,9,5,2,2,2,2,2,2]) P3
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact59 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [18,2,2,2,2,2,2,2,2,1]) := by
  have P1 := pair (v:=[10,7,3,3,2,1]) (y:=[18,2,2,2,2]) part4211y2222
    part652221y12 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[18,2,2,2,2,2,2,2,2]) P1
    part521y2222 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[18,2,2,2,2,2,2,2,2,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact60 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [16,4,2,2,2,2,2,2,2,1]) := by
  have P1 := single (v:=[7,6,3,2,2]) (y:=[16,2,2]) part31y22
    part55222y10 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,2,2,1]) (y:=[16,4,2,2,2,2,2]) part43111y4222
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[16,4,2,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[16,4,2,2,2,2,2,2,2,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact61 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [13,7,2,2,2,2,2,2,2,1]) := by
  have P1 := pair (v:=[5,4,4,3,2,2,1,1]) (y:=[13,7,2]) part5211y72
    part4432yd (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,1]) (y:=[13,7,2,2,2]) P1
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,1,1]) (y:=[13,7,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[13,7,2,2,2,2,2,2,2]) P3
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[13,7,2,2,2,2,2,2,2,1]) P4
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact62 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [12,8,2,2,2,2,2,2,2,1]) := by
  have P1 := pair (v:=[5,4,4,3,2,2,1,1]) (y:=[12,8,2]) part5311y82
    part4422yc (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,1]) (y:=[12,8,2,2,2]) P1
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,1,1]) (y:=[12,8,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[12,8,2,2,2,2,2,2,2]) P3
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[12,8,2,2,2,2,2,2,2,1]) P4
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact63 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [11,9,2,2,2,2,2,2,2,1]) := by
  have P1 := pair (v:=[8,6,2,2,1]) (y:=[9,2,2,2,2,2]) part52211y92
    part422y2222 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,7,5,3,2,2,1,1]) (y:=[11,9,2,2,2,2,2]) P1
    part4331yb (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[11,9,2,2,2,2,2,2,2]) P2
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[11,9,2,2,2,2,2,2,2,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact64 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [10,10,2,2,2,2,2,2,2,1]) := by
  have P1 := single (v:=[8,6,4,2]) (y:=[10,10]) part4321ya
    part4321ya (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,6,4,3,2,2,1,1]) (y:=[10,10,2,2,2]) part321y222
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,2,1]) (y:=[10,10,2,2,2,2,2]) P2
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[10,10,2,2,2,2,2,2,2]) P3
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[10,10,2,2,2,2,2,2,2,1]) P4
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact65 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [17,2,2,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[10,7,5,3,1,1]) (y:=[17,2,2,2,2,2]) part4321y22222
    part643211y11 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[17,2,2,2,2,2,2,2]) P1
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[17,2,2,2,2,2,2,2,2,2]) P2
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact66 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [16,3,2,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[10,7,5,3,2,1]) (y:=[16,2,2,2,2,2,2]) part5331y222222
    part642211y10 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,2,1,1]) (y:=[16,2,2,2,2,2,2,2,2]) P1
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[16,3,2,2,2,2,2,2,2,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact67 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [15,4,2,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[10,7,5,3,1,1]) (y:=[15,4,2,2,2,2]) part4422y42222
    part633111yf (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[15,4,2,2,2,2,2,2]) P1
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[15,4,2,2,2,2,2,2,2,2]) P2
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact68 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [14,5,2,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[10,7,5,3,1,1]) (y:=[14,5,2,2,2,2]) part4432y52222
    part632111ye (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[14,5,2,2,2,2,2,2]) P1
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[14,5,2,2,2,2,2,2,2,2]) P2
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact69 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [12,7,2,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[6,4,4,3,2,2,1,1]) (y:=[12,7,2,2]) part6311y722
    part4422yc (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,1,1]) (y:=[12,7,2,2,2,2]) P1
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[12,7,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[12,7,2,2,2,2,2,2,2,2]) P3
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact70 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [11,8,2,2,2,2,2,2,2,2]) := by
  have P1 := single (v:=[8,5,5,2,1]) (y:=[11,8,2]) (relax part5311y82)
    part4331yb (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,5,5,3,2,2,1,1]) (y:=[11,8,2,2,2,2]) part321y222
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[11,8,2,2,2,2,2,2]) P2
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[11,8,2,2,2,2,2,2,2,2]) P3
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact71 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [10,9,2,2,2,2,2,2,2,2]) := by
  have P1 := single (v:=[7,6,5,1]) (y:=[10,9]) part333y9
    part4321ya (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[7,6,5,3,2,1,1]) (y:=[10,9,2,2,2]) (relax part321y222)
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,1]) (y:=[10,9,2,2,2,2,2,2]) part321y222
    P2 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[10,9,2,2,2,2,2,2,2,2]) P3
    part211y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact72 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [14,4,3,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[6,5,4,3,2,2,1,1]) (y:=[14,4,2,2,2]) part631y4222
    part54221ye (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,2,1]) (y:=[14,4,2,2,2,2,2]) P1
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,1,1]) (y:=[14,4,2,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[14,4,3,2,2,2,2,2,2,2]) P3
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact73 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [9,9,3,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[4,4,3,3,3,2,1]) (y:=[9,9,2]) part4421y92
    part333y9 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,2]) (y:=[9,9,2,2,2]) P1
    part211y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,1]) (y:=[9,9,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,1,1]) (y:=[9,9,2,2,2,2,2,2,2]) P3
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,9,3,2,2,2,2,2,2,2]) P4
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

#print axioms compact37

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyFive
