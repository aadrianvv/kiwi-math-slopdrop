import KiwiLean.S0047.FiniteSixRegion46
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Certified six-row packet inequalities at degrees 46–49. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packetSix46x0 :
    SixData 36 [4,3,1] [8,6,5,4,4,3,3,2,1,1,1] 8 8 6 6 5 8 16 22 28 33 := by decide +kernel
private theorem packetSix46x1 :
    SixData 36 [4,3,1,1] [7,6,5,4,4,3,3,2,1,1,1] 8 7 6 6 5 8 15 21 27 32 := by decide +kernel
private theorem packetSix46x2 :
    SixData 36 [7,3,1,1] [7,6,5,4,3,2,2,2,1,1,1] 7 6 6 5 4 7 13 19 24 28 := by decide +kernel
private theorem packetSix46x3 :
    SixData 36 [5,3,1,1] [7,6,5,4,3,3,3,2,1,1,1] 9 7 6 5 4 9 16 22 27 31 := by decide +kernel

theorem sixCones46_valid : ∀ p ∈ sixCones46, SixCone.valid 36 p := by
  simp only [sixCones46,List.forall_mem_cons]
  exact ⟨six_cone (i:=36) sixAtom4_3_1x2_2_1_1_1_1 (by decide) packetSix46x0,
    six_cone (i:=36) sixAtom4_3_1_1x2_2_2_1_1_1 (by decide) packetSix46x1,
    six_cone (i:=36) sixAtom7_3_1_1x3_2_2_2_2_1 (by decide) packetSix46x2,
    six_cone (i:=36) sixAtom5_3_1_1x2_2_2_2_1_1 (by decide) packetSix46x3,by simp⟩
private theorem packetSix47x0 :
    SixData 37 [4,2,1,1] [10,8,7,6,5,3] 10 8 7 6 5 10 18 25 31 36 := by decide +kernel
private theorem packetSix47x1 :
    SixData 37 [5,2,1,1] [10,8,7,6,4,3] 10 8 7 6 4 10 18 25 31 35 := by decide +kernel
private theorem packetSix47x2 :
    SixData 37 [6,4,1] [7,6,5,4,4,3,3,2,1,1] 8 7 6 6 5 8 15 21 27 32 := by decide +kernel
private theorem packetSix47x3 :
    SixData 37 [4,3,2,1] [10,8,7,6,5,1] 10 8 7 6 5 10 18 25 31 36 := by decide +kernel
private theorem packetSix47x4 :
    SixData 37 [7,4,1] [7,6,5,4,4,3,2,2,1,1] 8 7 6 5 4 8 15 21 26 30 := by decide +kernel

theorem sixCones47_valid : ∀ p ∈ sixCones47, SixCone.valid 37 p := by
  simp only [sixCones47,List.forall_mem_cons]
  exact ⟨six_cone (i:=37) sixAtom4_2_1_1x2_2_1_1_1_1 (by decide) packetSix47x0,
    six_cone (i:=37) sixAtom5_2_1_1x2_2_2_1_1_1 (by decide) packetSix47x1,
    six_cone (i:=37) sixAtom6_4_1x3_3_2_1_1_1 (by decide) packetSix47x2,
    six_cone (i:=37) sixAtom4_2_1_1x3_1_1_1_1_1 (by decide) packetSix47x0,
    six_cone (i:=37) sixAtom6_4_1x4_3_1_1_1_1 (by decide) packetSix47x2,
    six_cone (i:=37) sixAtom6_4_1x4_2_2_1_1_1 (by decide) packetSix47x2,
    six_cone (i:=37) sixAtom4_3_2_1x2_2_2_2_1_1 (by decide) packetSix47x3,
    six_cone (i:=37) sixAtom6_4_1x5_2_1_1_1_1 (by decide) packetSix47x2,
    six_cone (i:=37) sixAtom7_4_1x4_4_1_1_1_1 (by decide) packetSix47x4,by simp⟩
private theorem packetSix48x0 :
    SixData 38 [4,3,1] [8,7,5,4,4,3,3,2,2,1,1] 8 8 7 6 5 8 16 23 29 34 := by decide +kernel
private theorem packetSix48x1 :
    SixData 38 [4,3,2] [8,6,5,4,4,3,3,2,2,1,1] 8 8 6 6 5 8 16 22 28 33 := by decide +kernel
private theorem packetSix48x2 :
    SixData 38 [4,3,2,1] [7,6,5,4,4,3,3,2,2,1,1] 8 7 6 6 5 8 15 21 27 32 := by decide +kernel
private theorem packetSix48x3 :
    SixData 38 [5,3,2,1] [7,6,5,4,3,3,3,2,2,1,1] 9 7 6 5 4 9 16 22 27 31 := by decide +kernel

theorem sixCones48_valid : ∀ p ∈ sixCones48, SixCone.valid 38 p := by
  simp only [sixCones48,List.forall_mem_cons]
  exact ⟨six_cone (i:=38) sixAtom4_3_1x2_2_1_1_1_1 (by decide) packetSix48x0,
    six_cone (i:=38) sixAtom4_3_2x2_2_2_1_1_1 (by decide) packetSix48x1,
    six_cone (i:=38) sixAtom4_3_2_1x2_2_2_2_1_1 (by decide) packetSix48x2,
    six_cone (i:=38) sixAtom5_3_2_1x2_2_2_2_2_1 (by decide) packetSix48x3,by simp⟩
private theorem packetSix49x0 :
    SixData 39 [4,2,1,1] [11,8,7,6,5,3,1] 11 8 7 6 5 11 19 26 32 37 := by decide +kernel
private theorem packetSix49x1 :
    SixData 39 [6,4,1,1] [7,6,5,4,4,3,3,2,1,1,1] 8 7 6 6 5 8 15 21 27 32 := by decide +kernel
private theorem packetSix49x2 :
    SixData 39 [5,3,1,1] [7,6,5,5,4,4,3,2,1,1,1] 10 8 7 6 3 10 18 25 31 34 := by decide +kernel
private theorem packetSix49x3 :
    SixData 39 [6,4,1] [8,6,5,4,4,3,3,2,1,1,1] 8 8 6 6 5 8 16 22 28 33 := by decide +kernel

theorem sixCones49_valid : ∀ p ∈ sixCones49, SixCone.valid 39 p := by
  simp only [sixCones49,List.forall_mem_cons]
  exact ⟨six_cone (i:=39) sixAtom4_2_1_1x2_2_1_1_1_1 (by decide) packetSix49x0,
    six_cone (i:=39) sixAtom6_4_1_1x3_3_3_1_1_1 (by decide) packetSix49x1,
    six_cone (i:=39) sixAtom6_4_1_1x3_3_2_2_1_1 (by decide) packetSix49x1,
    six_cone (i:=39) sixAtom6_4_1_1x3_2_2_2_2_1 (by decide) packetSix49x1,
    six_cone (i:=39) sixAtom6_4_1_1x4_4_1_1_1_1 (by decide) packetSix49x1,
    six_cone (i:=39) sixAtom5_3_1_1x2_2_2_2_1_1 (by decide) packetSix49x2,
    six_cone (i:=39) sixAtom6_4_1x3_3_2_1_1_1 (by decide) packetSix49x3,by simp⟩

#print axioms sixCones49_valid
end
end KiwiLean.S0047.FiniteCore
