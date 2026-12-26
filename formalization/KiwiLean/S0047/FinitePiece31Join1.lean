import KiwiLean.S0047.FinitePiece31Low
import KiwiLean.S0047.FinitePiece31Mid
import KiwiLean.S0047.FinitePiece31Upper

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem relax {α μ : YoungDiagram} (H : Both α μ) : SomeSign α μ := ⟨true,H true⟩

theorem compact37 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,7,6,3,1]) := by
  have P1 := pair (v:=[9,5,3,3]) (y:=[7,7,6]) part44221y76
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1]) (y:=[7,7,7,6,3]) P1
    part6211y73 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,7,6,3,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact38 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,7,7,4,4,1]) := by
  have P1 := pair (v:=[9,6,5,1,1]) (y:=[7,7,4,4]) part53111y74
    part3332y74 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1]) (y:=[8,7,7,4,4]) P1
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,7,7,4,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact39 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,7,5,4,1]) := by
  have P1 := single (v:=[9,5,3,2]) (y:=[7,7,5]) part4111y7
    part43221y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1]) (y:=[7,7,7,5,4]) part6311y74
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,7,5,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact40 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,6,6,6,4,1]) := by
  have P1 := pair (v:=[9,6,5,3,1]) (y:=[8,6,6,4]) part5331y84
    part44211y66 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1]) (y:=[8,6,6,6,4]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,6,6,6,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact41 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,6,6,4,1]) := by
  have P1 := single (v:=[9,5,3,2]) (y:=[7,6,6]) part4111y7
    part43221y66 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1]) (y:=[7,7,6,6,4]) part6311y74
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,6,6,4,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact42 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,6,5,5,5,1]) := by
  have P1 := pair (v:=[6,5,4]) (y:=[9,5,1]) part321y51
    part333y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[6,5,4,3,2,1]) (y:=[9,6,5,1]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,2,1]) (y:=[9,6,5,5,1]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,6,5,5,5,1]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact43 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,7,5,5,5,1]) := by
  have P1 := single (v:=[6,4,3]) (y:=[8,5]) part311y5
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,2,1]) (y:=[8,7,5,5]) part53211y75
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1]) (y:=[8,7,5,5,5]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,7,5,5,5,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact44 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,6,6,5,5,1]) := by
  have P1 := single (v:=[6,5,3]) (y:=[8,6]) part321y6
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,2,1]) (y:=[8,6,6,5]) part43211y65
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1]) (y:=[8,6,6,5,5]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,6,6,5,5,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact45 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,6,5,5,1]) := by
  have P1 := pair (v:=[9,6,5,3,1]) (y:=[7,7,5,5]) part5331y75
    part44211y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1]) (y:=[7,7,6,5,5]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,6,5,5,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact46 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,6,6,6,5,1]) := by
  have P1 := pair (v:=[9,6,5,3,1]) (y:=[7,6,6,5]) part5331y66
    part44211y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1]) (y:=[7,6,6,6,5]) P1
    part321y6 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,6,6,6,5,1]) P2
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact47 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,9,7,2,2,2]) := by
  have P1 := single (v:=[9,6,3,3,1]) (y:=[9,9,2,2]) part52211y92
    part4421y92 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,9,7,2,2,2]) part5211y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact48 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,8,8,2,2,2]) := by
  have P1 := single (v:=[7,5,3,1]) (y:=[8,8]) part332y8
    part4211y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,2,1,1]) (y:=[9,8,8,2]) part43211y92
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,8,8,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact49 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,9,6,3,2,2]) := by
  have P1 := single (v:=[7,5,3,1,1]) (y:=[9,6,2]) part321y6
    (relax part5321y92) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,1,1]) (y:=[9,9,6,2,2]) part5321y92
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,9,6,3,2,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact50 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,8,7,3,2,2]) := by
  have P1 := single (v:=[7,5,5,1,1]) (y:=[9,8,2]) part333y9
    (relax part5311y82) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,1,1]) (y:=[9,8,7,2,2]) part3321y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,8,7,3,2,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact51 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,8,8,3,2,2]) := by
  have P1 := pair (v:=[6,3,2,1,1]) (y:=[8,3,2]) part5311y82
    part21y3 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,1,1,1]) (y:=[8,8,3,2,2]) P1
    part3331y82 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,8,8,3,2,2]) P2
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact52 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,9,5,4,2,2]) := by
  have P1 := single (v:=[6,5,2,1,1]) (y:=[9,4,2]) part22y4
    (relax part5321y92) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,2,1]) (y:=[9,9,4,2,2]) part4331y92
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,9,5,4,2,2]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact53 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,7,7,4,2,2]) := by
  have P1 := single (v:=[9,6,5,1,1]) (y:=[9,7,4,2]) part3332y74
    part53111y92 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,7,7,4,2,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact54 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,8,7,4,2,2]) := by
  have P1 := pair (v:=[7,5,4,1,1,1]) (y:=[8,7,4]) part6311y74
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,2,1,1]) (y:=[8,8,7,4]) P1
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,8,7,4,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact55 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,7,6,2,2]) := by
  have P1 := single (v:=[9,6,5,1,1]) (y:=[7,7,6,2]) (relax part3321y72)
    part53311y76 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,7,6,2,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact56 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,9,5,3,3,2]) := by
  have P1 := single (v:=[9,5,3,2,1]) (y:=[9,9,2]) part51111y9
    part4322y92 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,9,5,3,3,2]) part6311y533
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact57 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,7,7,3,3,2]) := by
  have P1 := single (v:=[7,5,5,1,1]) (y:=[9,7,3]) part333y9
    (relax part5311y73) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,1,1]) (y:=[9,7,7,3,2]) part3321y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,7,7,3,3,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact58 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,8,7,3,3,2]) := by
  have P1 := single (v:=[5,4,2]) (y:=[8,3]) part21y3
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[7,5,3,3,1]) (y:=[8,8,3]) part4211y8
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,1,1]) (y:=[8,8,7,3,2]) part5211y72
    P2 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,8,7,3,3,2]) P3
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact59 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,9,4,4,3,2]) := by
  have P1 := single (v:=[9,5,3,2,1]) (y:=[9,9,2]) part51111y9
    part4322y92 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,9,4,4,3,2]) part6311y443
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact60 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,7,5,3,2]) := by
  have P1 := single (v:=[9,6,5,1,1]) (y:=[7,7,5,3]) (relax part5311y73)
    part33321y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,7,5,3,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact61 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,7,4,4,2]) := by
  have P1 := single (v:=[9,6,5,1,1]) (y:=[7,7,4,4]) part3332y74
    (relax part53111y74) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,7,4,4,2]) part3321y72
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P2

theorem compact62 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,5,5,5,5,2]) := by
  have P1 := pair (v:=[6,5,4,1]) (y:=[9,5,2]) part421y52
    part333y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,2,1]) (y:=[9,5,5,5,2]) P1
    part33211y55 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,5,5,5,5,2]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact63 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,6,5,5,5,2]) := by
  have P1 := single (v:=[6,5,3]) (y:=[8,6]) part321y6
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[6,5,4,3,2,1]) (y:=[8,6,5,2]) part421y52
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,2,1]) (y:=[8,6,5,5,2]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,6,5,5,5,2]) P3
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact64 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,5,5,5,2]) := by
  have P1 := pair (v:=[6,5,3,3,2]) (y:=[7,5,5,2]) part421y52
    part552y75 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,2,1]) (y:=[7,7,5,5,2]) P1
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,5,5,5,2]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact65 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [9,9,4,3,3,3]) := by
  have P1 := pair (v:=[9,6,5,1]) (y:=[9,9,3]) part432111y93
    part333y9 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,1,1]) (y:=[9,9,4,3,3]) P1
    part331y43 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[9,9,4,3,3,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact66 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,7,7,3,3,3]) := by
  have P1 := single (v:=[7,5,3,3]) (y:=[8,7,3]) part4211y8
    (relax part442y73) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,1,1]) (y:=[8,7,7,3,3]) part52111y73
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,7,7,3,3,3]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact67 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,7,4,3,3]) := by
  have P1 := single (v:=[4,4,4,2,1,1,1]) (y:=[7,7,3]) part4111y7
    (relax part442y73) (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[9,6,3,3]) (y:=[7,7,4,3]) part22y4
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,7,4,3,3]) part52111y73
    P2 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact68 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,5,5,5,5,3]) := by
  have P1 := single (v:=[6,4,3]) (y:=[8,5]) part311y5
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,5,5,3,2,1]) (y:=[8,5,5,5]) part5311y55
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,1,1]) (y:=[8,5,5,5,5]) P2
    part311y5 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,5,5,5,5,3]) P3
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact69 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,5,4,4,4]) := by
  have P1 := pair (v:=[6,5,3,3,2]) (y:=[7,4,4,4]) part542y74
    part521y44 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,2,1]) (y:=[7,7,4,4,4]) P1
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,5,4,4,4]) P2
    part311y5 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact70 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [8,8,8,2,2,2,1]) := by
  have P1 := pair (v:=[7,5,4,1,1]) (y:=[8,8,2]) part5311y82
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[8,6,5,3,2,1,1]) (y:=[8,8,8,2]) P1
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1]) (y:=[8,8,8,2,2,2]) P2
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,8,8,2,2,2,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact71 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,7,3,3,3,1]) := by
  have P1 := pair (v:=[4,4,4,2,1,1,1]) (y:=[7,7,3]) part442y73
    part4111y7 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,5,3,3]) (y:=[7,7,3,3]) P1
    part21y3 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1]) (y:=[7,7,7,3,3,3]) P2
    part6211y73 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,7,3,3,3,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact72 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,7,4,2,2,2]) := by
  have P1 := pair (v:=[7,5,3,3,2]) (y:=[7,7,4,2]) part5211y72
    (relax part542y74) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,2,1,1]) (y:=[7,7,7,4,2]) P1
    part4111y7 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,7,4,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact73 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [7,7,7,3,3,2,2]) := by
  have P1 := single (v:=[7,5,5,1,1]) (y:=[7,7,3,2]) part333y72
    (relax part5311y73) (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[9,6,5,3,3,1,1]) (y:=[7,7,7,3,2,2]) part3321y72
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,7,7,3,3,2,2]) P2
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

#print axioms compact37

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne
