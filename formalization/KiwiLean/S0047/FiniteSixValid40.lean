import KiwiLean.S0047.FiniteSixRegion40
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Certified six-row packet inequalities at degrees 40–44. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packetSix40x0 :
    SixData 30 [6,4,1] [7,5,4,3,3,2,2,1,1,1] 7 6 5 4 4 7 13 18 22 26 := by decide +kernel
private theorem packetSix40x1 :
    SixData 30 [5,3,1,1] [6,5,4,4,3,3,2,1,1,1] 8 6 6 5 3 8 14 20 25 28 := by decide +kernel
private theorem packetSix40x2 :
    SixData 30 [6,4,1,1] [6,5,4,3,3,2,2,1,1,1] 6 6 5 4 4 6 12 17 21 25 := by decide +kernel

theorem sixCones40_valid : ∀ p ∈ sixCones40, SixCone.valid 30 p := by
  simp only [sixCones40,List.forall_mem_cons]
  exact ⟨six_cone (i:=30) sixAtom6_4_1x3_3_2_1_1_1 (by decide) packetSix40x0,
    six_cone (i:=30) sixAtom5_3_1_1x2_2_2_2_1_1 (by decide) packetSix40x1,
    six_cone (i:=30) sixAtom6_4_1_1x3_2_2_2_2_1 (by decide) packetSix40x2,
    six_cone (i:=30) sixAtom6_4_1_1x3_3_3_1_1_1 (by decide) packetSix40x2,
    six_cone (i:=30) sixAtom6_4_1_1x3_3_2_2_1_1 (by decide) packetSix40x2,
    six_cone (i:=30) sixAtom6_4_1_1x4_4_1_1_1_1 (by decide) packetSix40x2,by simp⟩
private theorem packetSix41x0 :
    SixData 31 [6,5,1] [7,5,4,3,3,2,2,1,1,1] 7 6 5 4 4 7 13 18 22 26 := by decide +kernel
private theorem packetSix41x1 :
    SixData 31 [5,2,1,1] [6,5,5,4,4,3,2,1,1,1] 10 8 6 3 3 10 18 24 27 30 := by decide +kernel

theorem sixCones41_valid : ∀ p ∈ sixCones41, SixCone.valid 31 p := by
  simp only [sixCones41,List.forall_mem_cons]
  exact ⟨six_cone (i:=31) sixAtom6_5_1x3_3_2_2_1_1 (by decide) packetSix41x0,
    six_cone (i:=31) sixAtom6_5_1x4_4_1_1_1_1 (by decide) packetSix41x0,
    six_cone (i:=31) sixAtom5_2_1_1x2_2_2_1_1_1 (by decide) packetSix41x1,
    six_cone (i:=31) sixAtom6_5_1x4_3_2_1_1_1 (by decide) packetSix41x0,by simp⟩
private theorem packetSix42x0 :
    SixData 32 [4,2,1,1] [10,8,6,5,3,2] 10 8 6 5 3 10 18 24 29 32 := by decide +kernel
private theorem packetSix42x1 :
    SixData 32 [6,3,2,1] [6,5,4,4,3,2,2,2,1,1] 8 6 6 5 3 8 14 20 25 28 := by decide +kernel
private theorem packetSix42x2 :
    SixData 32 [5,3,2,1] [6,5,4,4,3,3,2,2,1,1] 8 6 6 5 4 8 14 20 25 29 := by decide +kernel
private theorem packetSix42x3 :
    SixData 32 [5,3,2] [7,5,4,4,3,3,2,2,1,1] 8 7 6 5 4 8 15 21 26 30 := by decide +kernel
private theorem packetSix42x4 :
    SixData 32 [4,2,2,1] [10,8,6,5,3,1] 10 8 6 5 3 10 18 24 29 32 := by decide +kernel
private theorem packetSix42x5 :
    SixData 32 [5,4,2,1] [6,5,4,3,3,3,2,2,1,1] 9 6 5 4 4 9 15 20 24 28 := by decide +kernel

theorem sixCones42_valid : ∀ p ∈ sixCones42, SixCone.valid 32 p := by
  simp only [sixCones42,List.forall_mem_cons]
  exact ⟨six_cone (i:=32) sixAtom4_2_1_1x2_2_1_1_1_1 (by decide) packetSix42x0,
    six_cone (i:=32) sixAtom6_3_2_1x2_2_2_2_2_2 (by decide) packetSix42x1,
    six_cone (i:=32) sixAtom5_3_2_1x2_2_2_2_2_1 (by decide) packetSix42x2,
    six_cone (i:=32) sixAtom5_3_2x2_2_2_2_1_1 (by decide) packetSix42x3,
    six_cone (i:=32) sixAtom4_2_2_1x2_2_2_1_1_1 (by decide) packetSix42x4,
    six_cone (i:=32) sixAtom5_4_2_1x2_2_2_2_2_2 (by decide) packetSix42x5,by simp⟩
private theorem packetSix43x0 :
    SixData 33 [5,2,1,1] [10,8,6,5,3,2] 10 8 6 5 3 10 18 24 29 32 := by decide +kernel
private theorem packetSix43x1 :
    SixData 33 [6,5,1] [7,6,4,3,3,2,2,2,1,1] 7 6 6 6 4 7 13 19 25 29 := by decide +kernel
private theorem packetSix43x2 :
    SixData 33 [5,5,2] [7,5,4,3,3,3,2,2,1,1] 9 7 5 4 4 9 16 21 25 29 := by decide +kernel

theorem sixCones43_valid : ∀ p ∈ sixCones43, SixCone.valid 33 p := by
  simp only [sixCones43,List.forall_mem_cons]
  exact ⟨six_cone (i:=33) sixAtom5_2_1_1x2_2_2_1_1_1 (by decide) packetSix43x0,
    six_cone (i:=33) sixAtom6_5_1x3_3_2_2_1_1 (by decide) packetSix43x1,
    six_cone (i:=33) sixAtom6_5_1x4_4_1_1_1_1 (by decide) packetSix43x1,
    six_cone (i:=33) sixAtom5_5_2x3_2_2_2_2_1 (by decide) packetSix43x2,
    six_cone (i:=33) sixAtom6_5_1x4_3_2_1_1_1 (by decide) packetSix43x1,
    six_cone (i:=33) sixAtom6_5_1x5_2_2_1_1_1 (by decide) packetSix43x1,by simp⟩
private theorem packetSix44x0 :
    SixData 34 [4,2,1,1] [7,6,5,4,4,3,2,2,1,1,1] 8 7 6 5 4 8 15 21 26 30 := by decide +kernel
private theorem packetSix44x1 :
    SixData 34 [5,2,1,1] [7,6,5,4,3,3,2,2,1,1,1] 7 6 6 5 4 7 13 19 24 28 := by decide +kernel
private theorem packetSix44x2 :
    SixData 34 [5,3,1,1] [7,6,4,4,3,3,2,2,1,1,1] 8 7 6 6 4 8 15 21 27 31 := by decide +kernel

theorem sixCones44_valid : ∀ p ∈ sixCones44, SixCone.valid 34 p := by
  simp only [sixCones44,List.forall_mem_cons]
  exact ⟨six_cone (i:=34) sixAtom4_2_1_1x2_2_1_1_1_1 (by decide) packetSix44x0,
    six_cone (i:=34) sixAtom5_2_1_1x2_2_2_1_1_1 (by decide) packetSix44x1,
    six_cone (i:=34) sixAtom5_3_1_1x2_2_2_2_1_1 (by decide) packetSix44x2,by simp⟩

#print axioms sixCones44_valid
end
end KiwiLean.S0047.FiniteCore
