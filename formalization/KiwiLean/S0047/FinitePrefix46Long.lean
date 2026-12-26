import KiwiLean.S0047.FiniteTwistTable26
import KiwiLean.S0047.FiniteSevenPeak
import KiwiLean.S0047.FiniteUniversalPeel

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram Shape Twist Seven
set_option maxHeartbeats 1500000

theorem long22 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [22,3,3,3]) := by
  rw [show [9,6,5,3,3,2,1,1,1] = finiteSourceRows 21 from rfl,source_as_rows]
  apply table31.signed valid31
  · rw [columnShape_card];decide
  · exact Nat.le_of_lt (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr
      (by rw [columnShape_rowLen];decide : 0 < (columnShape [22,3,3,3]).rowLen 7)))
  · rw [columnShape_rowLen];decide
  rw [profile_eq (l:=[22,3,3,3]) (h:=22) (by decide)]
  decide +kernel

theorem long21 : Both (rowsShape [9,6,5,3,3,2,1,1,1]) (columnShape [21,3,3,3,1]) := by
  rw [show [9,6,5,3,3,2,1,1,1] = finiteSourceRows 21 from rfl,source_as_rows]
  apply table31.signed valid31
  · rw [columnShape_card];decide
  · exact Nat.le_of_lt (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr
      (by rw [columnShape_rowLen];decide : 0 < (columnShape [21,3,3,3,1]).rowLen 7)))
  · rw [columnShape_rowLen];decide
  rw [profile_eq (l:=[21,3,3,3,1]) (h:=21) (by decide)]
  decide +kernel

#print axioms long22
#print axioms long21
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
