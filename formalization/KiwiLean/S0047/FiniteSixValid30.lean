import KiwiLean.S0047.FiniteSixRegion30
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Certified six-row packet inequalities at degrees 30–35. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packetSix30x0 :
    SixData 20 [6,4,1] [5,4,3,2,2,1,1,1] 5 4 4 3 3 5 9 13 16 19 := by decide +kernel
private theorem packetSix30x1 :
    SixData 20 [5,4,2,1] [4,3,3,2,2,2,1,1] 6 6 4 2 0 6 12 16 18 18 := by decide +kernel
private theorem packetSix30x2 :
    SixData 20 [6,5,1] [5,4,3,2,1,1,1,1] 5 4 4 3 2 5 9 13 16 18 := by decide +kernel
private theorem packetSix30x3 :
    SixData 20 [5,4,2] [5,3,3,2,2,2,1,1] 6 6 5 2 0 6 12 17 19 19 := by decide +kernel
private theorem packetSix30x4 :
    SixData 20 [6,4,2] [5,3,3,2,2,1,1,1] 6 5 4 3 0 6 11 15 18 18 := by decide +kernel

theorem sixCones30_valid : ∀ p ∈ sixCones30, SixCone.valid 20 p := by
  simp only [sixCones30,List.forall_mem_cons]
  exact ⟨six_cone (i:=20) sixAtom6_4_1x3_3_2_1_1_1 (by decide) packetSix30x0,
    six_cone (i:=20) sixAtom5_4_2_1x2_2_2_2_2_2 (by decide) packetSix30x1,
    six_cone (i:=20) sixAtom6_5_1x3_3_2_2_1_1 (by decide) packetSix30x2,
    six_cone (i:=20) sixAtom5_4_2x2_2_2_2_2_1 (by decide) packetSix30x3,
    six_cone (i:=20) sixAtom6_4_2x3_3_3_1_1_1 (by decide) packetSix30x4,
    six_cone (i:=20) sixAtom6_5_1x4_4_1_1_1_1 (by decide) packetSix30x2,
    six_cone (i:=20) sixAtom6_4_1x4_3_1_1_1_1 (by decide) packetSix30x0,by simp⟩
private theorem packetSix31x0 :
    SixData 21 [5,3,1,1] [5,4,3,2,2,2,1,1,1] 6 5 4 3 3 6 11 15 18 21 := by decide +kernel
private theorem packetSix31x1 :
    SixData 21 [6,3,1,1] [5,4,3,2,2,1,1,1,1] 5 4 4 4 3 5 9 13 17 20 := by decide +kernel
private theorem packetSix31x2 :
    SixData 21 [6,3,2,1] [5,3,3,2,2,1,1,1,1] 6 5 4 4 0 6 11 15 19 19 := by decide +kernel
private theorem packetSix31x3 :
    SixData 21 [5,2,1,1] [5,4,4,2,2,2,1,1,1] 8 6 5 3 0 8 14 19 22 22 := by decide +kernel
private theorem packetSix31x4 :
    SixData 21 [3,3,1,1] [9,6,5,2,1] 9 6 5 2 1 9 15 20 22 23 := by decide +kernel

theorem sixCones31_valid : ∀ p ∈ sixCones31, SixCone.valid 21 p := by
  simp only [sixCones31,List.forall_mem_cons]
  exact ⟨six_cone (i:=21) sixAtom5_3_1_1x2_2_2_2_1_1 (by decide) packetSix31x0,
    six_cone (i:=21) sixAtom6_3_1_1x2_2_2_2_2_1 (by decide) packetSix31x1,
    six_cone (i:=21) sixAtom6_3_2_1x2_2_2_2_2_2 (by decide) packetSix31x2,
    six_cone (i:=21) sixAtom5_2_1_1x2_2_2_1_1_1 (by decide) packetSix31x3,
    six_cone (i:=21) sixAtom3_3_1_1x2_2_1_1_1_1 (by decide) packetSix31x4,by simp⟩
private theorem packetSix32x0 :
    SixData 22 [5,3,1,1] [5,4,3,3,2,2,1,1,1] 6 5 4 4 3 6 11 15 19 22 := by decide +kernel
private theorem packetSix32x1 :
    SixData 22 [5,4,2,1] [5,3,3,2,2,2,1,1,1] 6 6 5 3 0 6 12 17 20 20 := by decide +kernel
private theorem packetSix32x2 :
    SixData 22 [5,4,1,1] [5,4,3,2,2,2,1,1,1] 6 5 4 3 3 6 11 15 18 21 := by decide +kernel
private theorem packetSix32x3 :
    SixData 22 [4,2,1,1] [5,4,4,3,3,2,1,1,1] 8 6 5 3 2 8 14 19 22 24 := by decide +kernel

theorem sixCones32_valid : ∀ p ∈ sixCones32, SixCone.valid 22 p := by
  simp only [sixCones32,List.forall_mem_cons]
  exact ⟨six_cone (i:=22) sixAtom5_3_1_1x2_2_2_2_1_1 (by decide) packetSix32x0,
    six_cone (i:=22) sixAtom5_3_1_1x3_3_1_1_1_1 (by decide) packetSix32x0,
    six_cone (i:=22) sixAtom5_4_2_1x2_2_2_2_2_2 (by decide) packetSix32x1,
    six_cone (i:=22) sixAtom5_4_1_1x2_2_2_2_2_1 (by decide) packetSix32x2,
    six_cone (i:=22) sixAtom4_2_1_1x2_2_1_1_1_1 (by decide) packetSix32x3,by simp⟩
private theorem packetSix33x0 :
    SixData 23 [3,2,2,1] [5,4,4,3,3,2,2,1,1] 8 6 5 4 2 8 14 19 23 25 := by decide +kernel
private theorem packetSix33x1 :
    SixData 23 [5,3,2,2] [5,3,3,2,2,2,2,1,1] 8 6 5 2 0 8 14 19 21 21 := by decide +kernel
private theorem packetSix33x2 :
    SixData 23 [7,3,2] [6,4,3,2,2,1,1,1,1] 6 4 4 4 3 6 10 14 18 21 := by decide +kernel
private theorem packetSix33x3 :
    SixData 23 [5,3,2,1] [5,4,3,2,2,2,2,1,1] 8 5 4 3 2 8 13 17 20 22 := by decide +kernel
private theorem packetSix33x4 :
    SixData 23 [5,3,2] [6,4,3,2,2,2,2,1,1] 8 6 4 3 2 8 14 18 21 23 := by decide +kernel
private theorem packetSix33x5 :
    SixData 23 [3,3,2,1] [9,7,5,2,1] 9 7 5 2 1 9 16 21 23 24 := by decide +kernel

theorem sixCones33_valid : ∀ p ∈ sixCones33, SixCone.valid 23 p := by
  simp only [sixCones33,List.forall_mem_cons]
  exact ⟨six_cone (i:=23) sixAtom3_2_2_1x2_2_1_1_1_1 (by decide) packetSix33x0,
    six_cone (i:=23) sixAtom5_3_2_2x2_2_2_2_2_2 (by decide) packetSix33x1,
    six_cone (i:=23) sixAtom7_3_2x3_3_2_2_1_1 (by decide) packetSix33x2,
    six_cone (i:=23) sixAtom5_3_2_1x2_2_2_2_2_1 (by decide) packetSix33x3,
    six_cone (i:=23) sixAtom5_3_2x2_2_2_2_1_1 (by decide) packetSix33x4,
    six_cone (i:=23) sixAtom3_3_2_1x2_2_2_1_1_1 (by decide) packetSix33x5,
    six_cone (i:=23) sixAtom7_3_2x4_2_2_2_1_1 (by decide) packetSix33x2,by simp⟩
private theorem packetSix34x0 :
    SixData 24 [4,2,2] [6,4,4,3,3,2,2,1,1] 8 6 6 4 2 8 14 20 24 26 := by decide +kernel
private theorem packetSix34x1 :
    SixData 24 [5,4,2,1] [5,4,3,2,2,2,2,1,1] 8 5 4 3 2 8 13 17 20 22 := by decide +kernel
private theorem packetSix34x2 :
    SixData 24 [5,3,2,1] [5,4,3,3,2,2,2,1,1] 6 6 5 4 2 6 12 17 21 23 := by decide +kernel
private theorem packetSix34x3 :
    SixData 24 [5,3,2] [6,4,3,3,2,2,2,1,1] 6 6 6 4 2 6 12 18 22 24 := by decide +kernel
private theorem packetSix34x4 :
    SixData 24 [4,2,2,1] [9,7,5,3,1] 9 7 5 3 1 9 16 21 24 25 := by decide +kernel

theorem sixCones34_valid : ∀ p ∈ sixCones34, SixCone.valid 24 p := by
  simp only [sixCones34,List.forall_mem_cons]
  exact ⟨six_cone (i:=24) sixAtom4_2_2x2_2_1_1_1_1 (by decide) packetSix34x0,
    six_cone (i:=24) sixAtom5_4_2_1x2_2_2_2_2_2 (by decide) packetSix34x1,
    six_cone (i:=24) sixAtom5_3_2_1x2_2_2_2_2_1 (by decide) packetSix34x2,
    six_cone (i:=24) sixAtom5_3_2x2_2_2_2_1_1 (by decide) packetSix34x3,
    six_cone (i:=24) sixAtom4_2_2_1x2_2_2_1_1_1 (by decide) packetSix34x4,by simp⟩
private theorem packetSix35x0 :
    SixData 25 [3,2,2,1] [6,4,4,3,3,2,2,1,1,1] 8 6 6 4 3 8 14 20 24 27 := by decide +kernel
private theorem packetSix35x1 :
    SixData 25 [5,3,2,1,1] [5,4,3,2,2,2,2,1,1,1] 8 5 4 3 3 8 13 17 20 23 := by decide +kernel
private theorem packetSix35x2 :
    SixData 25 [7,3,1,1] [6,5,3,2,2,1,1,1,1,1] 6 5 5 4 3 6 11 16 20 23 := by decide +kernel
private theorem packetSix35x3 :
    SixData 25 [7,2,1,1] [6,5,4,2,2,1,1,1,1,1] 6 5 5 4 4 6 11 16 20 24 := by decide +kernel

theorem sixCones35_valid : ∀ p ∈ sixCones35, SixCone.valid 25 p := by
  simp only [sixCones35,List.forall_mem_cons]
  exact ⟨six_cone (i:=25) sixAtom3_2_2_1x2_2_1_1_1_1 (by decide) packetSix35x0,
    six_cone (i:=25) sixAtom5_3_2_1_1x2_2_2_2_2_2 (by decide) packetSix35x1,
    six_cone (i:=25) sixAtom7_3_1_1x3_3_3_1_1_1 (by decide) packetSix35x2,
    six_cone (i:=25) sixAtom7_3_1_1x3_2_2_2_2_1 (by decide) packetSix35x2,
    six_cone (i:=25) sixAtom7_3_1_1x3_3_2_2_1_1 (by decide) packetSix35x2,
    six_cone (i:=25) sixAtom7_2_1_1x3_3_2_1_1_1 (by decide) packetSix35x3,by simp⟩

#print axioms sixCones35_valid
end
end KiwiLean.S0047.FiniteCore
