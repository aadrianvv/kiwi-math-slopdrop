import KiwiLean.S0047.FiniteSixRegion62
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Certified six-row packet inequalities at degrees 62–64. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packetSix62x0 :
    SixData 52 [3,2,2,1] [12,10,8,7,6,6,4,1] 12 12 10 8 7 12 24 34 42 49 := by decide +kernel
private theorem packetSix62x1 :
    SixData 52 [6,2,2,1,1] [12,10,8,7,6,4,3] 12 10 8 7 6 12 22 30 37 43 := by decide +kernel
private theorem packetSix62x2 :
    SixData 52 [4,2,2,1] [12,10,8,7,6,6,3,1] 12 12 10 8 7 12 24 34 42 49 := by decide +kernel
private theorem packetSix62x3 :
    SixData 52 [6,2,2,1] [12,10,8,7,6,4,3,1] 12 10 8 7 6 12 22 30 37 43 := by decide +kernel
private theorem packetSix62x4 :
    SixData 52 [4,2,2,1,1] [12,10,8,7,6,6,3] 12 12 10 8 7 12 24 34 42 49 := by decide +kernel

theorem sixCones62_valid : ∀ p ∈ sixCones62, SixCone.valid 52 p := by
  simp only [sixCones62,List.forall_mem_cons]
  exact ⟨six_cone (i:=52) sixAtom3_2_2_1x2_2_1_1_1_1 (by decide) packetSix62x0,
    six_cone (i:=52) sixAtom6_2_2_1_1x2_2_2_2_2_2 (by decide) packetSix62x1,
    six_cone (i:=52) sixAtom4_2_2_1x2_2_2_1_1_1 (by decide) packetSix62x2,
    six_cone (i:=52) sixAtom6_2_2_1x2_2_2_2_2_1 (by decide) packetSix62x3,
    six_cone (i:=52) sixAtom4_2_2_1_1x2_2_2_2_1_1 (by decide) packetSix62x4,by simp⟩
private theorem packetSix63x0 :
    SixData 53 [4,2,1,1] [9,8,7,6,6,5,4,3,2,2,1,1,1] 12 9 8 7 5 12 21 29 36 41 := by decide +kernel
private theorem packetSix63x1 :
    SixData 53 [5,2,1,1] [9,8,7,6,5,5,4,3,2,2,1,1,1] 10 9 8 7 6 10 19 27 34 40 := by decide +kernel
private theorem packetSix63x2 :
    SixData 53 [6,4,1,1] [9,8,6,5,5,4,4,3,2,2,1,1,1] 10 9 8 8 6 10 19 27 35 41 := by decide +kernel
private theorem packetSix63x3 :
    SixData 53 [5,3,1,1] [9,8,6,6,5,5,4,3,2,2,1,1,1] 12 10 9 8 4 12 22 31 39 43 := by decide +kernel
private theorem packetSix63x4 :
    SixData 53 [6,2,1,1] [9,8,7,6,5,4,4,3,2,2,1,1,1] 9 8 8 7 6 9 17 25 32 38 := by decide +kernel

theorem sixCones63_valid : ∀ p ∈ sixCones63, SixCone.valid 53 p := by
  simp only [sixCones63,List.forall_mem_cons]
  exact ⟨six_cone (i:=53) sixAtom4_2_1_1x2_2_1_1_1_1 (by decide) packetSix63x0,
    six_cone (i:=53) sixAtom5_2_1_1x2_2_2_1_1_1 (by decide) packetSix63x1,
    six_cone (i:=53) sixAtom6_4_1_1x3_2_2_2_2_1 (by decide) packetSix63x2,
    six_cone (i:=53) sixAtom6_4_1_1x3_3_2_2_1_1 (by decide) packetSix63x2,
    six_cone (i:=53) sixAtom5_3_1_1x2_2_2_2_1_1 (by decide) packetSix63x3,
    six_cone (i:=53) sixAtom6_2_1_1x3_3_1_1_1_1 (by decide) packetSix63x4,by simp⟩
private theorem packetSix64x0 :
    SixData 54 [3,2,2,1] [13,10,8,7,6,6,4,1,1] 13 12 10 8 7 13 25 35 43 50 := by decide +kernel
private theorem packetSix64x1 :
    SixData 54 [6,3,1,1] [9,8,6,6,5,5,4,3,2,2,1,1,1] 12 10 9 8 4 12 22 31 39 43 := by decide +kernel
private theorem packetSix64x2 :
    SixData 54 [6,3,2,1] [9,7,6,6,5,5,4,3,2,2,1,1,1] 12 10 9 7 4 12 22 31 38 42 := by decide +kernel
private theorem packetSix64x3 :
    SixData 54 [6,2,1,1] [9,8,7,6,5,5,4,3,2,2,1,1,1] 10 9 8 7 6 10 19 27 34 40 := by decide +kernel
private theorem packetSix64x4 :
    SixData 54 [7,2,1,1] [9,8,7,6,5,5,3,3,2,2,1,1,1] 10 9 8 7 6 10 19 27 34 40 := by decide +kernel
private theorem packetSix64x5 :
    SixData 54 [4,2,1,1,1] [13,10,8,7,6,6,3,2] 13 12 10 8 7 13 25 35 43 50 := by decide +kernel

theorem sixCones64_valid : ∀ p ∈ sixCones64, SixCone.valid 54 p := by
  simp only [sixCones64,List.forall_mem_cons]
  exact ⟨six_cone (i:=54) sixAtom3_2_2_1x2_2_1_1_1_1 (by decide) packetSix64x0,
    six_cone (i:=54) sixAtom6_3_1_1x2_2_2_2_2_1 (by decide) packetSix64x1,
    six_cone (i:=54) sixAtom6_3_2_1x2_2_2_2_2_2 (by decide) packetSix64x2,
    six_cone (i:=54) sixAtom6_2_1_1x3_2_2_1_1_1 (by decide) packetSix64x3,
    six_cone (i:=54) sixAtom7_2_1_1x3_3_2_1_1_1 (by decide) packetSix64x4,
    six_cone (i:=54) sixAtom6_2_1_1x3_3_1_1_1_1 (by decide) packetSix64x3,
    six_cone (i:=54) sixAtom4_2_1_1_1x2_2_2_1_1_1 (by decide) packetSix64x5,by simp⟩

#print axioms sixCones64_valid
end
end KiwiLean.S0047.FiniteCore
