import KiwiLean.S0047.FiniteSixRegion50
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Certified six-row packet inequalities at degrees 50–54. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packetSix50x0 :
    SixData 40 [4,3,1] [8,7,5,5,4,4,3,2,2,1,1] 10 8 8 7 4 10 18 26 33 37 := by decide +kernel
private theorem packetSix50x1 :
    SixData 40 [4,3,2] [8,6,5,5,4,4,3,2,2,1,1] 10 8 8 6 4 10 18 26 32 36 := by decide +kernel
private theorem packetSix50x2 :
    SixData 40 [6,4,2] [8,6,5,4,3,3,3,2,2,1,1] 9 8 6 5 4 9 17 23 28 32 := by decide +kernel
private theorem packetSix50x3 :
    SixData 40 [7,4,1] [8,7,5,4,3,3,2,2,2,1,1] 8 7 6 6 5 8 15 21 27 32 := by decide +kernel
private theorem packetSix50x4 :
    SixData 40 [4,3,2,1] [7,6,5,5,4,4,3,2,2,1,1] 10 8 7 6 4 10 18 25 31 35 := by decide +kernel

theorem sixCones50_valid : ∀ p ∈ sixCones50, SixCone.valid 40 p := by
  simp only [sixCones50,List.forall_mem_cons]
  exact ⟨six_cone (i:=40) sixAtom4_3_1x2_2_1_1_1_1 (by decide) packetSix50x0,
    six_cone (i:=40) sixAtom4_3_2x2_2_2_1_1_1 (by decide) packetSix50x1,
    six_cone (i:=40) sixAtom6_4_2x3_2_2_2_2_1 (by decide) packetSix50x2,
    six_cone (i:=40) sixAtom7_4_1x4_4_1_1_1_1 (by decide) packetSix50x3,
    six_cone (i:=40) sixAtom6_4_2x4_2_2_2_1_1 (by decide) packetSix50x2,
    six_cone (i:=40) sixAtom7_4_1x4_3_2_1_1_1 (by decide) packetSix50x3,
    six_cone (i:=40) sixAtom4_3_2_1x2_2_2_2_1_1 (by decide) packetSix50x4,
    six_cone (i:=40) sixAtom7_4_1x5_2_2_1_1_1 (by decide) packetSix50x3,by simp⟩
private theorem packetSix51x0 :
    SixData 41 [3,2,2,1] [11,9,7,6,5,4,1] 11 9 7 6 5 11 20 27 33 38 := by decide +kernel
private theorem packetSix51x1 :
    SixData 41 [5,3,2] [8,6,5,5,4,4,3,2,2,1,1] 10 8 8 6 4 10 18 26 32 36 := by decide +kernel
private theorem packetSix51x2 :
    SixData 41 [6,3,2,1] [7,6,5,5,4,3,3,2,2,1,1] 10 7 6 6 4 10 17 23 29 33 := by decide +kernel
private theorem packetSix51x3 :
    SixData 41 [6,4,2] [8,6,5,4,4,3,3,2,2,1,1] 8 8 6 6 5 8 16 22 28 33 := by decide +kernel
private theorem packetSix51x4 :
    SixData 41 [6,4,1] [8,7,5,4,4,3,3,2,2,1,1] 8 8 7 6 5 8 16 23 29 34 := by decide +kernel

theorem sixCones51_valid : ∀ p ∈ sixCones51, SixCone.valid 41 p := by
  simp only [sixCones51,List.forall_mem_cons]
  exact ⟨six_cone (i:=41) sixAtom3_2_2_1x2_2_1_1_1_1 (by decide) packetSix51x0,
    six_cone (i:=41) sixAtom5_3_2x2_2_2_2_1_1 (by decide) packetSix51x1,
    six_cone (i:=41) sixAtom6_3_2_1x2_2_2_2_2_2 (by decide) packetSix51x2,
    six_cone (i:=41) sixAtom6_4_2x3_3_3_1_1_1 (by decide) packetSix51x3,
    six_cone (i:=41) sixAtom6_4_2x3_2_2_2_2_1 (by decide) packetSix51x3,
    six_cone (i:=41) sixAtom6_4_2x3_3_2_2_1_1 (by decide) packetSix51x3,
    six_cone (i:=41) sixAtom6_4_1x3_3_2_1_1_1 (by decide) packetSix51x4,by simp⟩
private theorem packetSix52x0 :
    SixData 42 [4,2,1,1] [8,7,6,5,4,4,3,2,2,1,1,1] 8 8 7 6 5 8 16 23 29 34 := by decide +kernel
private theorem packetSix52x1 :
    SixData 42 [4,3,1,1] [8,7,5,5,4,4,3,2,2,1,1,1] 10 8 8 7 4 10 18 26 33 37 := by decide +kernel
private theorem packetSix52x2 :
    SixData 42 [4,3,2,1] [8,6,5,5,4,4,3,2,2,1,1,1] 10 8 8 6 4 10 18 26 32 36 := by decide +kernel

theorem sixCones52_valid : ∀ p ∈ sixCones52, SixCone.valid 42 p := by
  simp only [sixCones52,List.forall_mem_cons]
  exact ⟨six_cone (i:=42) sixAtom4_2_1_1x2_2_1_1_1_1 (by decide) packetSix52x0,
    six_cone (i:=42) sixAtom4_3_1_1x2_2_2_1_1_1 (by decide) packetSix52x1,
    six_cone (i:=42) sixAtom4_3_2_1x2_2_2_2_1_1 (by decide) packetSix52x2,by simp⟩
private theorem packetSix53x0 :
    SixData 43 [4,2,1,1] [8,7,6,5,5,4,3,2,2,1,1,1] 10 8 7 6 4 10 18 25 31 35 := by decide +kernel
private theorem packetSix53x1 :
    SixData 43 [5,2,1,1] [8,7,6,5,4,4,3,2,2,1,1,1] 8 8 7 6 5 8 16 23 29 34 := by decide +kernel
private theorem packetSix53x2 :
    SixData 43 [6,4,1,1] [8,7,5,4,4,3,3,2,2,1,1,1] 8 8 7 6 5 8 16 23 29 34 := by decide +kernel
private theorem packetSix53x3 :
    SixData 43 [5,3,1,1] [8,7,5,5,4,4,3,2,2,1,1,1] 10 8 8 7 4 10 18 26 33 37 := by decide +kernel
private theorem packetSix53x4 :
    SixData 43 [6,2,1,1] [8,7,6,5,4,3,3,2,2,1,1,1] 8 7 6 6 5 8 15 21 27 32 := by decide +kernel

theorem sixCones53_valid : ∀ p ∈ sixCones53, SixCone.valid 43 p := by
  simp only [sixCones53,List.forall_mem_cons]
  exact ⟨six_cone (i:=43) sixAtom4_2_1_1x2_2_1_1_1_1 (by decide) packetSix53x0,
    six_cone (i:=43) sixAtom5_2_1_1x2_2_2_1_1_1 (by decide) packetSix53x1,
    six_cone (i:=43) sixAtom6_4_1_1x3_2_2_2_2_1 (by decide) packetSix53x2,
    six_cone (i:=43) sixAtom6_4_1_1x3_3_2_2_1_1 (by decide) packetSix53x2,
    six_cone (i:=43) sixAtom5_3_1_1x2_2_2_2_1_1 (by decide) packetSix53x3,
    six_cone (i:=43) sixAtom6_2_1_1x3_3_1_1_1_1 (by decide) packetSix53x4,
    six_cone (i:=43) sixAtom5_2_1_1x3_2_1_1_1_1 (by decide) packetSix53x1,by simp⟩
private theorem packetSix54x0 :
    SixData 44 [4,3,1] [9,7,6,5,4,4,3,3,2,1,1,1] 9 8 7 6 6 9 17 24 30 36 := by decide +kernel
private theorem packetSix54x1 :
    SixData 44 [4,3,1,1] [8,7,6,5,4,4,3,3,2,1,1,1] 8 8 7 6 6 8 16 23 29 35 := by decide +kernel
private theorem packetSix54x2 :
    SixData 44 [4,3,3,1] [8,6,5,5,4,4,3,3,2,1,1,1] 10 8 8 6 6 10 18 26 32 38 := by decide +kernel
private theorem packetSix54x3 :
    SixData 44 [4,3,3,1,1] [7,6,5,5,4,4,3,3,2,1,1,1] 10 8 7 6 6 10 18 25 31 37 := by decide +kernel

theorem sixCones54_valid : ∀ p ∈ sixCones54, SixCone.valid 44 p := by
  simp only [sixCones54,List.forall_mem_cons]
  exact ⟨six_cone (i:=44) sixAtom4_3_1x2_2_1_1_1_1 (by decide) packetSix54x0,
    six_cone (i:=44) sixAtom4_3_1_1x2_2_2_1_1_1 (by decide) packetSix54x1,
    six_cone (i:=44) sixAtom4_3_1_1x4_1_1_1_1_1 (by decide) packetSix54x1,
    six_cone (i:=44) sixAtom4_3_3_1x2_2_2_2_2_1 (by decide) packetSix54x2,
    six_cone (i:=44) sixAtom4_3_3_1_1x2_2_2_2_2_2 (by decide) packetSix54x3,by simp⟩

#print axioms sixCones54_valid
end
end KiwiLean.S0047.FiniteCore
