import KiwiLean.S0047.FiniteSixRegion56
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Certified six-row packet inequalities at degrees 56–59. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packetSix56x0 :
    SixData 46 [4,3,1] [9,8,6,5,4,4,3,3,2,2,1,1] 9 8 8 6 6 9 17 25 31 37 := by decide +kernel
private theorem packetSix56x1 :
    SixData 46 [4,3,2] [9,7,6,5,4,4,3,3,2,2,1,1] 9 8 7 6 6 9 17 24 30 36 := by decide +kernel
private theorem packetSix56x2 :
    SixData 46 [4,3,2,1] [8,7,6,5,4,4,3,3,2,2,1,1] 8 8 7 6 6 8 16 23 29 35 := by decide +kernel
private theorem packetSix56x3 :
    SixData 46 [4,3,3,1] [8,7,5,5,4,4,3,3,2,2,1,1] 10 8 8 7 6 10 18 26 33 39 := by decide +kernel

theorem sixCones56_valid : ∀ p ∈ sixCones56, SixCone.valid 46 p := by
  simp only [sixCones56,List.forall_mem_cons]
  exact ⟨six_cone (i:=46) sixAtom4_3_1x2_2_1_1_1_1 (by decide) packetSix56x0,
    six_cone (i:=46) sixAtom4_3_2x2_2_2_1_1_1 (by decide) packetSix56x1,
    six_cone (i:=46) sixAtom4_3_2_1x2_2_2_2_1_1 (by decide) packetSix56x2,
    six_cone (i:=46) sixAtom4_3_2x4_1_1_1_1_1 (by decide) packetSix56x1,
    six_cone (i:=46) sixAtom4_3_3_1x2_2_2_2_2_1 (by decide) packetSix56x3,by simp⟩
private theorem packetSix57x0 :
    SixData 47 [4,3,1] [9,8,6,5,5,4,3,3,2,2,1,1] 10 9 8 6 6 10 19 27 33 39 := by decide +kernel
private theorem packetSix57x1 :
    SixData 47 [4,3,2] [9,7,6,5,5,4,3,3,2,2,1,1] 10 9 7 6 6 10 19 26 32 38 := by decide +kernel
private theorem packetSix57x2 :
    SixData 47 [5,3,2,1] [8,7,6,5,4,4,3,3,2,2,1,1] 8 8 7 6 6 8 16 23 29 35 := by decide +kernel
private theorem packetSix57x3 :
    SixData 47 [6,3,2,1] [8,7,6,5,4,3,3,3,2,2,1,1] 9 8 7 6 5 9 17 24 30 35 := by decide +kernel
private theorem packetSix57x4 :
    SixData 47 [4,2,1,1] [12,10,8,6,5,3,3,2] 12 10 8 6 6 12 22 30 36 42 := by decide +kernel

theorem sixCones57_valid : ∀ p ∈ sixCones57, SixCone.valid 47 p := by
  simp only [sixCones57,List.forall_mem_cons]
  exact ⟨six_cone (i:=47) sixAtom4_3_1x2_2_1_1_1_1 (by decide) packetSix57x0,
    six_cone (i:=47) sixAtom4_3_2x2_2_2_1_1_1 (by decide) packetSix57x1,
    six_cone (i:=47) sixAtom5_3_2_1x2_2_2_2_2_1 (by decide) packetSix57x2,
    six_cone (i:=47) sixAtom6_3_2_1x2_2_2_2_2_2 (by decide) packetSix57x3,
    six_cone (i:=47) sixAtom4_2_1_1x3_1_1_1_1_1 (by decide) packetSix57x4,by simp⟩
private theorem packetSix58x0 :
    SixData 48 [4,2,1,1] [9,8,7,5,4,4,3,3,2,2,1,1,1] 9 8 8 7 6 9 17 25 32 38 := by decide +kernel
private theorem packetSix58x1 :
    SixData 48 [4,3,1,1] [9,8,6,5,4,4,3,3,2,2,1,1,1] 9 8 8 6 6 9 17 25 31 37 := by decide +kernel
private theorem packetSix58x2 :
    SixData 48 [4,3,2,1] [9,7,6,5,4,4,3,3,2,2,1,1,1] 9 8 7 6 6 9 17 24 30 36 := by decide +kernel
private theorem packetSix58x3 :
    SixData 48 [4,3,2,1,1] [8,7,6,5,4,4,3,3,2,2,1,1,1] 8 8 7 6 6 8 16 23 29 35 := by decide +kernel

theorem sixCones58_valid : ∀ p ∈ sixCones58, SixCone.valid 48 p := by
  simp only [sixCones58,List.forall_mem_cons]
  exact ⟨six_cone (i:=48) sixAtom4_2_1_1x2_2_1_1_1_1 (by decide) packetSix58x0,
    six_cone (i:=48) sixAtom4_3_1_1x2_2_2_1_1_1 (by decide) packetSix58x1,
    six_cone (i:=48) sixAtom4_3_2_1x2_2_2_2_1_1 (by decide) packetSix58x2,
    six_cone (i:=48) sixAtom4_3_2_1_1x2_2_2_2_2_1 (by decide) packetSix58x3,by simp⟩
private theorem packetSix59x0 :
    SixData 49 [4,3,1] [9,8,6,6,5,4,4,3,2,2,1,1] 12 9 8 8 5 12 21 29 37 42 := by decide +kernel
private theorem packetSix59x1 :
    SixData 49 [4,4,2,1] [8,7,6,5,5,4,4,3,2,2,1,1] 10 8 8 7 6 10 18 26 33 39 := by decide +kernel
private theorem packetSix59x2 :
    SixData 49 [4,3,2] [9,7,6,6,5,4,4,3,2,2,1,1] 12 9 8 7 5 12 21 29 36 41 := by decide +kernel
private theorem packetSix59x3 :
    SixData 49 [4,4,2] [9,7,6,5,5,4,4,3,2,2,1,1] 10 9 8 7 6 10 19 27 34 40 := by decide +kernel

theorem sixCones59_valid : ∀ p ∈ sixCones59, SixCone.valid 49 p := by
  simp only [sixCones59,List.forall_mem_cons]
  exact ⟨six_cone (i:=49) sixAtom4_3_1x2_2_1_1_1_1 (by decide) packetSix59x0,
    six_cone (i:=49) sixAtom4_4_2_1x2_2_2_2_2_1 (by decide) packetSix59x1,
    six_cone (i:=49) sixAtom4_3_2x2_2_2_1_1_1 (by decide) packetSix59x2,
    six_cone (i:=49) sixAtom4_4_2_1x3_2_2_2_1_1 (by decide) packetSix59x1,
    six_cone (i:=49) sixAtom4_4_2_1x3_3_2_1_1_1 (by decide) packetSix59x1,
    six_cone (i:=49) sixAtom4_4_2x3_2_2_1_1_1 (by decide) packetSix59x3,by simp⟩

#print axioms sixCones59_valid
end
end KiwiLean.S0047.FiniteCore
