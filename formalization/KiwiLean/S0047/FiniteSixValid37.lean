import KiwiLean.S0047.FiniteSixRegion37
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Certified six-row packet inequalities at degrees 37–39. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packetSix37x0 :
    SixData 27 [3,3,1,1] [6,5,4,3,3,3,2,1,1,1] 9 6 5 4 3 9 15 20 24 27 := by decide +kernel
private theorem packetSix37x1 :
    SixData 27 [7,3,1,1] [6,5,4,2,2,2,1,1,1,1] 6 6 5 4 4 6 12 17 21 25 := by decide +kernel
private theorem packetSix37x2 :
    SixData 27 [6,3,2,1] [6,4,4,2,2,2,2,1,1,1] 8 8 6 3 0 8 16 22 25 25 := by decide +kernel
private theorem packetSix37x3 :
    SixData 27 [6,3,1,1] [6,5,4,2,2,2,2,1,1,1] 8 6 5 4 3 8 14 19 23 26 := by decide +kernel

theorem sixCones37_valid : ∀ p ∈ sixCones37, SixCone.valid 27 p := by
  simp only [sixCones37,List.forall_mem_cons]
  exact ⟨six_cone (i:=27) sixAtom3_3_1_1x2_2_1_1_1_1 (by decide) packetSix37x0,
    six_cone (i:=27) sixAtom7_3_1_1x3_3_3_1_1_1 (by decide) packetSix37x1,
    six_cone (i:=27) sixAtom7_3_1_1x3_2_2_2_2_1 (by decide) packetSix37x1,
    six_cone (i:=27) sixAtom6_3_2_1x2_2_2_2_2_2 (by decide) packetSix37x2,
    six_cone (i:=27) sixAtom7_3_1_1x3_3_2_2_1_1 (by decide) packetSix37x1,
    six_cone (i:=27) sixAtom6_3_1_1x3_2_2_2_1_1 (by decide) packetSix37x3,
    six_cone (i:=27) sixAtom6_3_1_1x2_2_2_2_2_1 (by decide) packetSix37x3,by simp⟩
private theorem packetSix38x0 :
    SixData 28 [4,3,1] [9,7,6,5,2,1] 9 7 6 5 2 9 16 22 27 29 := by decide +kernel
private theorem packetSix38x1 :
    SixData 28 [6,4,1] [6,5,4,3,3,2,2,1,1] 6 6 5 4 4 6 12 17 21 25 := by decide +kernel
private theorem packetSix38x2 :
    SixData 28 [6,5,1] [6,5,4,3,2,2,2,1,1] 6 6 5 4 3 6 12 17 21 24 := by decide +kernel
private theorem packetSix38x3 :
    SixData 28 [4,3,1,1] [9,7,6,5,2] 9 7 6 5 2 9 16 22 27 29 := by decide +kernel
private theorem packetSix38x4 :
    SixData 28 [4,2,1,1] [9,7,6,5,3] 9 7 6 5 3 9 16 22 27 30 := by decide +kernel
private theorem packetSix38x5 :
    SixData 28 [6,3,2,1] [9,7,5,4,1] 9 7 5 4 1 9 16 21 25 26 := by decide +kernel
private theorem packetSix38x6 :
    SixData 28 [6,4,2] [6,4,4,3,3,2,2,1,1] 8 6 6 4 2 8 14 20 24 26 := by decide +kernel

theorem sixCones38_valid : ∀ p ∈ sixCones38, SixCone.valid 28 p := by
  simp only [sixCones38,List.forall_mem_cons]
  exact ⟨six_cone (i:=28) sixAtom4_3_1x2_2_1_1_1_1 (by decide) packetSix38x0,
    six_cone (i:=28) sixAtom6_4_1x4_2_2_1_1_1 (by decide) packetSix38x1,
    six_cone (i:=28) sixAtom6_5_1x3_3_2_2_1_1 (by decide) packetSix38x2,
    six_cone (i:=28) sixAtom6_4_1x4_3_1_1_1_1 (by decide) packetSix38x1,
    six_cone (i:=28) sixAtom6_4_1x3_3_2_1_1_1 (by decide) packetSix38x1,
    six_cone (i:=28) sixAtom4_3_1_1x2_2_2_1_1_1 (by decide) packetSix38x3,
    six_cone (i:=28) sixAtom4_2_1_1x3_1_1_1_1_1 (by decide) packetSix38x4,
    six_cone (i:=28) sixAtom6_5_1x4_4_1_1_1_1 (by decide) packetSix38x2,
    six_cone (i:=28) sixAtom6_3_2_1x2_2_2_2_2_2 (by decide) packetSix38x5,
    six_cone (i:=28) sixAtom6_4_1x5_2_1_1_1_1 (by decide) packetSix38x1,
    six_cone (i:=28) sixAtom6_4_2x3_2_2_2_2_1 (by decide) packetSix38x6,by simp⟩
private theorem packetSix39x0 :
    SixData 29 [5,3,1] [9,7,6,5,2,1] 9 7 6 5 2 9 16 22 27 29 := by decide +kernel
private theorem packetSix39x1 :
    SixData 29 [6,5,1] [6,5,4,3,3,2,2,1,1] 6 6 5 4 4 6 12 17 21 25 := by decide +kernel
private theorem packetSix39x2 :
    SixData 29 [5,2,1,1] [9,7,6,5,3] 9 7 6 5 3 9 16 22 27 30 := by decide +kernel
private theorem packetSix39x3 :
    SixData 29 [5,3,2,1,1] [9,7,6,5] 9 7 6 5 0 9 16 22 27 27 := by decide +kernel
private theorem packetSix39x4 :
    SixData 29 [5,3,1,1] [9,7,6,5,2] 9 7 6 5 2 9 16 22 27 29 := by decide +kernel

theorem sixCones39_valid : ∀ p ∈ sixCones39, SixCone.valid 29 p := by
  simp only [sixCones39,List.forall_mem_cons]
  exact ⟨six_cone (i:=29) sixAtom5_3_1x3_2_1_1_1_1 (by decide) packetSix39x0,
    six_cone (i:=29) sixAtom6_5_1x3_3_2_2_1_1 (by decide) packetSix39x1,
    six_cone (i:=29) sixAtom6_5_1x5_2_2_1_1_1 (by decide) packetSix39x1,
    six_cone (i:=29) sixAtom6_5_1x4_4_1_1_1_1 (by decide) packetSix39x1,
    six_cone (i:=29) sixAtom5_2_1_1x2_2_2_1_1_1 (by decide) packetSix39x2,
    six_cone (i:=29) sixAtom6_5_1x4_3_2_1_1_1 (by decide) packetSix39x1,
    six_cone (i:=29) sixAtom5_3_2_1_1x2_2_2_2_2_2 (by decide) packetSix39x3,
    six_cone (i:=29) sixAtom5_3_1_1x2_2_2_2_1_1 (by decide) packetSix39x4,
    six_cone (i:=29) sixAtom6_5_1x6_2_1_1_1_1 (by decide) packetSix39x1,by simp⟩

#print axioms sixCones39_valid
end
end KiwiLean.S0047.FiniteCore
