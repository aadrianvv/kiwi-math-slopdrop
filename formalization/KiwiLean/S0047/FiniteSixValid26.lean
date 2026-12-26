import KiwiLean.S0047.FiniteSixRegion26
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Certified six-row packet inequalities at degrees 26–29. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packetSix26x0 :
    SixData 16 [6,4,2] [4,3,2,2,1,1,1] 4 4 3 3 0 4 8 11 14 14 := by decide +kernel
private theorem packetSix26x1 :
    SixData 16 [4,2,2] [7,6,4,1] 7 6 4 1 0 7 13 17 18 18 := by decide +kernel
private theorem packetSix26x2 :
    SixData 16 [4,4,2,2] [7,6,1] 7 6 1 0 0 7 13 14 14 14 := by decide +kernel
private theorem packetSix26x3 :
    SixData 16 [4,4,2,1] [7,6,2] 7 6 2 0 0 7 13 15 15 15 := by decide +kernel

theorem sixCones26_valid : ∀ p ∈ sixCones26, SixCone.valid 16 p := by
  simp only [sixCones26,List.forall_mem_cons]
  exact ⟨six_cone (i:=16) sixAtom6_4_2x3_3_2_2_1_1 (by decide) packetSix26x0,
    six_cone (i:=16) sixAtom6_4_2x3_2_2_2_2_1 (by decide) packetSix26x0,
    six_cone (i:=16) sixAtom6_4_2x3_3_3_1_1_1 (by decide) packetSix26x0,
    six_cone (i:=16) sixAtom4_2_2x2_2_1_1_1_1 (by decide) packetSix26x1,
    six_cone (i:=16) sixAtom4_4_2_2x2_2_2_2_2_2 (by decide) packetSix26x2,
    six_cone (i:=16) sixAtom4_4_2_1x2_2_2_2_2_1 (by decide) packetSix26x3,by simp⟩
private theorem packetSix27x0 :
    SixData 17 [4,2,2] [5,3,3,2,2,2,1,1] 6 6 5 2 0 6 12 17 19 19 := by decide +kernel
private theorem packetSix27x1 :
    SixData 17 [6,3,2,1] [4,3,2,2,1,1,1,1] 4 4 4 3 0 4 8 12 15 15 := by decide +kernel
private theorem packetSix27x2 :
    SixData 17 [6,2,2,1] [4,3,3,2,1,1,1,1] 6 4 4 2 0 6 10 14 16 16 := by decide +kernel
private theorem packetSix27x3 :
    SixData 17 [6,3,2] [5,3,2,2,1,1,1,1] 5 4 4 3 0 5 9 13 16 16 := by decide +kernel

theorem sixCones27_valid : ∀ p ∈ sixCones27, SixCone.valid 17 p := by
  simp only [sixCones27,List.forall_mem_cons]
  exact ⟨six_cone (i:=17) sixAtom4_2_2x2_2_1_1_1_1 (by decide) packetSix27x0,
    six_cone (i:=17) sixAtom6_3_2_1x2_2_2_2_2_2 (by decide) packetSix27x1,
    six_cone (i:=17) sixAtom6_2_2_1x2_2_2_2_2_1 (by decide) packetSix27x2,
    six_cone (i:=17) sixAtom6_3_2x3_2_2_2_1_1 (by decide) packetSix27x3,
    six_cone (i:=17) sixAtom6_3_2_1x3_3_3_1_1_1 (by decide) packetSix27x1,
    six_cone (i:=17) sixAtom6_3_2_1x3_2_2_2_2_1 (by decide) packetSix27x1,
    six_cone (i:=17) sixAtom6_3_2_1x3_3_2_2_1_1 (by decide) packetSix27x1,by simp⟩
private theorem packetSix28x0 :
    SixData 18 [4,3,1] [7,6,5,2] 7 6 5 2 0 7 13 18 20 20 := by decide +kernel
private theorem packetSix28x1 :
    SixData 18 [5,4,2] [4,3,3,2,2,2,1] 6 6 4 1 0 6 12 16 17 17 := by decide +kernel
private theorem packetSix28x2 :
    SixData 18 [6,3,2,1] [7,5,4] 7 5 4 0 0 7 12 16 16 16 := by decide +kernel
private theorem packetSix28x3 :
    SixData 18 [6,4,2] [4,3,3,2,2,1,1] 6 4 4 2 0 6 10 14 16 16 := by decide +kernel

theorem sixCones28_valid : ∀ p ∈ sixCones28, SixCone.valid 18 p := by
  simp only [sixCones28,List.forall_mem_cons]
  exact ⟨six_cone (i:=18) sixAtom4_3_1x2_2_1_1_1_1 (by decide) packetSix28x0,
    six_cone (i:=18) sixAtom5_4_2x2_2_2_2_2_1 (by decide) packetSix28x1,
    six_cone (i:=18) sixAtom6_3_2_1x2_2_2_2_2_2 (by decide) packetSix28x2,
    six_cone (i:=18) sixAtom6_4_2x3_3_2_2_1_1 (by decide) packetSix28x3,
    six_cone (i:=18) sixAtom6_4_2x3_2_2_2_2_1 (by decide) packetSix28x3,
    six_cone (i:=18) sixAtom6_4_2x3_3_3_1_1_1 (by decide) packetSix28x3,
    six_cone (i:=18) sixAtom6_4_2x4_2_2_2_1_1 (by decide) packetSix28x3,by simp⟩
private theorem packetSix29x0 :
    SixData 19 [5,3,1] [5,4,3,2,2,2,1,1] 6 5 4 3 2 6 11 15 18 20 := by decide +kernel
private theorem packetSix29x1 :
    SixData 19 [6,3,2,1] [4,3,3,2,2,1,1,1] 6 4 4 3 0 6 10 14 17 17 := by decide +kernel
private theorem packetSix29x2 :
    SixData 19 [5,3,2] [5,3,3,2,2,2,1,1] 6 6 5 2 0 6 12 17 19 19 := by decide +kernel
private theorem packetSix29x3 :
    SixData 19 [5,3,2,1] [4,3,3,2,2,2,1,1] 6 6 4 2 0 6 12 16 18 18 := by decide +kernel
private theorem packetSix29x4 :
    SixData 19 [3,3,2,1] [8,6,5,1] 8 6 5 1 0 8 14 19 20 20 := by decide +kernel
private theorem packetSix29x5 :
    SixData 19 [6,3,1] [5,4,3,2,2,1,1,1] 5 4 4 3 3 5 9 13 16 19 := by decide +kernel
private theorem packetSix29x6 :
    SixData 19 [6,3,2] [5,3,3,2,2,1,1,1] 6 5 4 3 0 6 11 15 18 18 := by decide +kernel
private theorem packetSix29x7 :
    SixData 19 [6,5,1] [5,4,3,1,1,1,1,1] 5 5 4 3 0 5 10 14 17 17 := by decide +kernel

theorem sixCones29_valid : ∀ p ∈ sixCones29, SixCone.valid 19 p := by
  simp only [sixCones29,List.forall_mem_cons]
  exact ⟨six_cone (i:=19) sixAtom5_3_1x3_2_1_1_1_1 (by decide) packetSix29x0,
    six_cone (i:=19) sixAtom6_3_2_1x2_2_2_2_2_2 (by decide) packetSix29x1,
    six_cone (i:=19) sixAtom5_3_2x2_2_2_2_1_1 (by decide) packetSix29x2,
    six_cone (i:=19) sixAtom5_3_2_1x2_2_2_2_2_1 (by decide) packetSix29x3,
    six_cone (i:=19) sixAtom3_3_2_1x2_2_2_1_1_1 (by decide) packetSix29x4,
    six_cone (i:=19) sixAtom6_3_1x4_2_1_1_1_1 (by decide) packetSix29x5,
    six_cone (i:=19) sixAtom5_3_2_1x3_3_2_1_1_1 (by decide) packetSix29x3,
    six_cone (i:=19) sixAtom6_3_2x3_2_2_2_1_1 (by decide) packetSix29x6,
    six_cone (i:=19) sixAtom6_3_2_1x3_2_2_2_2_1 (by decide) packetSix29x1,
    six_cone (i:=19) sixAtom6_5_1x3_3_2_2_1_1 (by decide) packetSix29x7,by simp⟩

#print axioms sixCones29_valid
end
end KiwiLean.S0047.FiniteCore
