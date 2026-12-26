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

theorem compact74 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [16,2,2,2,2,2,2,2,2,2,1]) := by
  have P1 := single (v:=[7,6,3,2,2]) (y:=[16,2,2]) part31y22
    part55222y10 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,2,2,1]) (y:=[16,2,2,2,2,2,2,2]) part43111y22222
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[16,2,2,2,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[16,2,2,2,2,2,2,2,2,2,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact75 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [14,4,2,2,2,2,2,2,2,2,1]) := by
  have P1 := pair (v:=[5,4,4,3,2,2,1,1]) (y:=[14,4,2,2]) part431y422
    part54221ye (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,1]) (y:=[14,4,2,2,2,2]) P1
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,1,1]) (y:=[14,4,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[14,4,2,2,2,2,2,2,2,2]) P3
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[14,4,2,2,2,2,2,2,2,2,1]) P4
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact76 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [11,7,2,2,2,2,2,2,2,2,1]) := by
  have P1 := pair (v:=[5,4,4,3,3,1,1,1]) (y:=[11,7,2,2]) part5411y722
    part4331yb (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,1]) (y:=[11,7,2,2,2,2]) P1
    part22y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,1,1]) (y:=[11,7,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[11,7,2,2,2,2,2,2,2,2]) P3
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[11,7,2,2,2,2,2,2,2,2,1]) P4
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact77 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [10,8,2,2,2,2,2,2,2,2,1]) := by
  have P1 := single (v:=[7,5,3,1]) (y:=[10,2,2,2]) (relax part321y222)
    part4321ya (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[7,5,5,3,3,1,1,1]) (y:=[10,8,2,2,2,2]) part5311y82
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,1,1]) (y:=[10,8,2,2,2,2,2,2]) P2
    part22y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[10,8,2,2,2,2,2,2,2,2]) P3
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[10,8,2,2,2,2,2,2,2,2,1]) P4
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact78 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [9,9,2,2,2,2,2,2,2,2,1]) := by
  have P1 := pair (v:=[4,3,3,3,3,2,1]) (y:=[9,9,1]) part4321y91
    part333y9 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,1]) (y:=[9,9,2,2,1]) P1
    part211y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,1,1]) (y:=[9,9,2,2,2,2,1]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[9,9,2,2,2,2,2,2,1]) P3
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,9,2,2,2,2,2,2,2,2,1]) P4
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact79 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [15,2,2,2,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[10,7,5,3,1,1]) (y:=[15,2,2,2,2,2,2]) part4422y222222
    part633111yf (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[15,2,2,2,2,2,2,2,2]) P1
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[15,2,2,2,2,2,2,2,2,2,2]) P2
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P3

theorem compact80 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [14,3,2,2,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[6,5,4,3,2,2,1,1]) (y:=[14,2,2,2,2,2]) part631y22222
    part54221ye (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,2,1]) (y:=[14,2,2,2,2,2,2,2]) P1
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,1,1]) (y:=[14,2,2,2,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[14,3,2,2,2,2,2,2,2,2,2]) P3
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact81 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [13,4,2,2,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[6,4,4,3,2,2,1,1]) (y:=[13,4,2,2,2]) part6211y4222
    part4432yd (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,1,1]) (y:=[13,4,2,2,2,2,2]) P1
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[13,4,2,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[13,4,2,2,2,2,2,2,2,2,2]) P3
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact82 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [12,5,2,2,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[6,4,4,3,2,2,1,1]) (y:=[12,5,2,2,2]) part6311y5222
    part4422yc (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,1,1]) (y:=[12,5,2,2,2,2,2]) P1
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[12,5,2,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[12,5,2,2,2,2,2,2,2,2,2]) P3
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact83 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [10,7,2,2,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[4,3,3,3,2,2,1,1]) (y:=[10,7,2]) part3321y72
    part4321ya (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,1]) (y:=[10,7,2,2,2]) P1
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,1,1]) (y:=[10,7,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[10,7,2,2,2,2,2,2,2]) P3
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[10,7,2,2,2,2,2,2,2,2,2]) P4
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact84 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [12,4,3,2,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[4,4,3,3,2,2,1,1]) (y:=[12,4,2,2]) part3311y422
    part4422yc (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,2]) (y:=[12,4,2,2,2,2]) P1
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,1]) (y:=[12,4,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,1,1]) (y:=[12,4,2,2,2,2,2,2,2,2]) P3
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[12,4,3,2,2,2,2,2,2,2,2]) P4
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact85 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [14,2,2,2,2,2,2,2,2,2,2,1]) := by
  have P1 := pair (v:=[10,7,5,3,1]) (y:=[14,2,2,2,2,2,2]) part43311y222222
    part54221ye (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,3,1,1]) (y:=[14,2,2,2,2,2,2,2,2]) P1
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[14,2,2,2,2,2,2,2,2,2,2]) P2
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[14,2,2,2,2,2,2,2,2,2,2,1]) P3
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact86 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [12,4,2,2,2,2,2,2,2,2,2,1]) := by
  have P1 := pair (v:=[5,4,4,3,2,2,1,1]) (y:=[12,4,2,2,2]) part442y4222
    part53211yc (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,1]) (y:=[12,4,2,2,2,2,2]) P1
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,1,1]) (y:=[12,4,2,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[12,4,2,2,2,2,2,2,2,2,2]) P3
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[12,4,2,2,2,2,2,2,2,2,2,1]) P4
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact87 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,8,2,2,2,2,2,2,2,2,2,1]) := by
  have P1 := single (v:=[5,4,3]) (y:=[8,2,2]) part31y22
    part332y8 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := single (v:=[5,4,4,3,2,1,1]) (y:=[8,8,2,2]) part4211y8
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,1]) (y:=[8,8,2,2,2,2,2]) part321y222
    P2 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,1,1]) (y:=[8,8,2,2,2,2,2,2,2]) P3
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[8,8,2,2,2,2,2,2,2,2,2]) P4
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P6 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,8,2,2,2,2,2,2,2,2,2,1]) P5
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P6

theorem compact88 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [13,2,2,2,2,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[6,4,4,3,3,2,1]) (y:=[13,2,2,2,2,2]) part631y22222
    part4432yd (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,1,1]) (y:=[13,2,2,2,2,2,2,2]) P1
    part211y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[13,2,2,2,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[13,2,2,2,2,2,2,2,2,2,2,2]) P3
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P4

theorem compact89 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [12,3,2,2,2,2,2,2,2,2,2,2]) := by
  have P1 := single (v:=[6,5,3,2]) (y:=[12,2,2]) part31y22
    part4422yc (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[6,5,4,3,2,2,1,1]) (y:=[12,2,2,2,2,2,2]) part4211y2222
    P1 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,1]) (y:=[12,2,2,2,2,2,2,2,2]) P2
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,1,1]) (y:=[12,2,2,2,2,2,2,2,2,2,2]) P3
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[12,3,2,2,2,2,2,2,2,2,2,2]) P4
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact90 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [11,4,2,2,2,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[4,3,3,3,3,1,1,1]) (y:=[11,4,2,2]) part3311y422
    part4331yb (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,1]) (y:=[11,4,2,2,2,2]) P1
    part22y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,1,1]) (y:=[11,4,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[11,4,2,2,2,2,2,2,2,2]) P3
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[11,4,2,2,2,2,2,2,2,2,2,2]) P4
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact91 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [10,5,2,2,2,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[4,3,3,3,2,2,1,1]) (y:=[10,5,2,2]) part3321y522
    part4321ya (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,1]) (y:=[10,5,2,2,2,2]) P1
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,1,1]) (y:=[10,5,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[10,5,2,2,2,2,2,2,2,2]) P3
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[10,5,2,2,2,2,2,2,2,2,2,2]) P4
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact92 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [10,4,3,2,2,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[4,4,3,3,2,2,1,1]) (y:=[10,4,2,2,2]) part4321y4222
    part4321ya (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,2]) (y:=[10,4,2,2,2,2,2]) P1
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,1]) (y:=[10,4,2,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,1,1]) (y:=[10,4,2,2,2,2,2,2,2,2,2]) P3
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[10,4,3,2,2,2,2,2,2,2,2,2]) P4
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact93 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [12,2,2,2,2,2,2,2,2,2,2,2,1]) := by
  have P1 := pair (v:=[5,4,4,3,2,2,1,1]) (y:=[12,2,2,2,2,2]) part5311y22222
    part4422yc (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,1]) (y:=[12,2,2,2,2,2,2,2]) P1
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,1,1]) (y:=[12,2,2,2,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[12,2,2,2,2,2,2,2,2,2,2,2]) P3
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[12,2,2,2,2,2,2,2,2,2,2,2,1]) P4
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact94 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [10,4,2,2,2,2,2,2,2,2,2,2,1]) := by
  have P1 := pair (v:=[5,4,2,1]) (y:=[4,2,2,2,2]) part422y422
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[5,4,4,3,2,2,1,1]) (y:=[10,4,2,2,2,2]) P1
    part4321ya (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,1]) (y:=[10,4,2,2,2,2,2,2]) P2
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,1,1]) (y:=[10,4,2,2,2,2,2,2,2,2]) P3
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[10,4,2,2,2,2,2,2,2,2,2,2]) P4
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P6 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[10,4,2,2,2,2,2,2,2,2,2,2,1]) P5
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P6

theorem compact95 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [11,2,2,2,2,2,2,2,2,2,2,2,2]) := by
  have P1 := single (v:=[4,3,3,3,2,1,1]) (y:=[11,2,2,2]) (relax part321y222)
    part4331yb (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,1]) (y:=[11,2,2,2,2,2,2]) part321y222
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,1,1]) (y:=[11,2,2,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[11,2,2,2,2,2,2,2,2,2,2]) P3
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[11,2,2,2,2,2,2,2,2,2,2,2,2]) P4
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact96 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [10,3,2,2,2,2,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[4,4,3,3,2,2,1,1]) (y:=[10,2,2,2,2,2]) part4321y22222
    part4321ya (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,2]) (y:=[10,2,2,2,2,2,2,2]) P1
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,2,1]) (y:=[10,2,2,2,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,1,1]) (y:=[10,2,2,2,2,2,2,2,2,2,2,2]) P3
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[10,3,2,2,2,2,2,2,2,2,2,2,2]) P4
    part21y3 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact97 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [10,2,2,2,2,2,2,2,2,2,2,2,2,1]) := by
  have P1 := single (v:=[5,4,4,3,2,1,1]) (y:=[10,2,2,2,2,2]) part4321ya
    part541y22222 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,3,1]) (y:=[10,2,2,2,2,2,2,2,2]) part321y222
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,3,1,1]) (y:=[10,2,2,2,2,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[10,2,2,2,2,2,2,2,2,2,2,2,2]) P3
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[10,2,2,2,2,2,2,2,2,2,2,2,2,1]) P4
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact98 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [9,2,2,2,2,2,2,2,2,2,2,2,2,2]) := by
  have P1 := single (v:=[4,3,3,3,2,1,1]) (y:=[9,2,2,2,2]) (relax part4211y2222)
    part333y9 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[10,7,5,1]) (y:=[9,2,2,2,2,2,2,2]) part321y222
    P1 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,1,1]) (y:=[9,2,2,2,2,2,2,2,2,2]) P2
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[9,2,2,2,2,2,2,2,2,2,2,2]) P3
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,2,2,2,2,2,2,2,2,2,2,2,2,2]) P4
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

theorem compact99 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [8,2,2,2,2,2,2,2,2,2,2,2,2,2,1]) := by
  have P1 := pair (v:=[3,3,3,2,2,1]) (y:=[8,2,2,2]) part321y222
    part332y8 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[3,3,3,3,2,2,1,1]) (y:=[8,2,2,2,2,2]) P1
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5]) (y:=[8,2,2,2,2,2,2,2]) P2
    part31y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,1]) (y:=[8,2,2,2,2,2,2,2,2,2]) P3
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,1,1]) (y:=[8,2,2,2,2,2,2,2,2,2,2,2]) P4
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P6 := pair (v:=[10,7,5,3,3,2,2,1,1]) (y:=[8,2,2,2,2,2,2,2,2,2,2,2,2,2]) P5
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P7 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,2,2,2,2,2,2,2,2,2,2,2,2,2,1]) P6
    part1y1 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P7

theorem compact100 : Both (rowsShape [10,7,5,3,3,2,2,1,1,1]) (columnShape [7,2,2,2,2,2,2,2,2,2,2,2,2,2,2]) := by
  have P1 := pair (v:=[6,4,3,3]) (y:=[2,2,2,2,2,2,2,2]) part4211y2222
    part44y2222 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P2 := pair (v:=[6,4,4,3,3,1,1,1]) (y:=[7,2,2,2,2,2,2,2,2]) P1
    part4111y7 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P3 := pair (v:=[10,7,5,3,1,1]) (y:=[7,2,2,2,2,2,2,2,2,2,2]) P2
    part22y22 (Or.inr (by decide +kernel)) (by decide +kernel)
  have P4 := pair (v:=[10,7,5,3,3,1,1,1]) (y:=[7,2,2,2,2,2,2,2,2,2,2,2,2]) P3
    part31y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  have P5 := pair (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,2,2,2,2,2,2,2,2,2,2,2,2,2,2]) P4
    part22y22 (Or.inl (by decide +kernel)) (by decide +kernel)
  exact P5

#print axioms compact74

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyFive
