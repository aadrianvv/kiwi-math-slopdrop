import KiwiLean.S0047.FiniteSixRegion60
import KiwiLean.S0047.FiniteSixCone0
import KiwiLean.S0047.FiniteSixCone1
import KiwiLean.S0047.FiniteSixCone2

/-! Certified six-row packet inequalities at degrees 60–61. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packetSix60x0 :
    SixData 50 [4,2,1,1] [12,9,8,7,6,6,3,1] 12 12 9 8 7 12 24 33 41 48 := by decide +kernel
private theorem packetSix60x1 :
    SixData 50 [6,3,1,1,1] [12,9,8,7,6,4,2] 12 9 8 7 6 12 21 29 36 42 := by decide +kernel
private theorem packetSix60x2 :
    SixData 50 [4,2,1,1,1] [12,9,8,7,6,6,3] 12 12 9 8 7 12 24 33 41 48 := by decide +kernel
private theorem packetSix60x3 :
    SixData 50 [6,2,1,1,1] [12,9,8,7,6,4,3] 12 9 8 7 6 12 21 29 36 42 := by decide +kernel

theorem sixCones60_valid : ∀ p ∈ sixCones60, SixCone.valid 50 p := by
  simp only [sixCones60,List.forall_mem_cons]
  exact ⟨six_cone (i:=50) sixAtom4_2_1_1x2_2_1_1_1_1 (by decide) packetSix60x0,
    six_cone (i:=50) sixAtom6_3_1_1_1x2_2_2_2_2_2 (by decide) packetSix60x1,
    six_cone (i:=50) sixAtom4_2_1_1_1x2_2_2_1_1_1 (by decide) packetSix60x2,
    six_cone (i:=50) sixAtom6_2_1_1_1x2_2_2_2_2_1 (by decide) packetSix60x3,
    six_cone (i:=50) sixAtom4_2_1_1x3_1_1_1_1_1 (by decide) packetSix60x0,by simp⟩
private theorem packetSix61x0 :
    SixData 51 [3,2,2,1] [12,10,8,7,6,5,4,1] 12 10 8 7 6 12 22 30 37 43 := by decide +kernel
private theorem packetSix61x1 :
    SixData 51 [4,2,2,1] [12,10,8,7,6,5,3,1] 12 10 8 7 6 12 22 30 37 43 := by decide +kernel
private theorem packetSix61x2 :
    SixData 51 [6,4,2] [9,7,6,5,5,4,4,3,2,2,1,1] 10 9 8 7 6 10 19 27 34 40 := by decide +kernel
private theorem packetSix61x3 :
    SixData 51 [6,3,2,1] [8,7,6,6,5,4,4,3,2,2,1,1] 12 8 8 7 5 12 20 28 35 40 := by decide +kernel
private theorem packetSix61x4 :
    SixData 51 [4,2,2,1,1] [12,10,8,7,6,5,3] 12 10 8 7 6 12 22 30 37 43 := by decide +kernel
private theorem packetSix61x5 :
    SixData 51 [6,4,1] [9,8,6,5,5,4,4,3,2,2,1,1] 10 9 8 8 6 10 19 27 35 41 := by decide +kernel

theorem sixCones61_valid : ∀ p ∈ sixCones61, SixCone.valid 51 p := by
  simp only [sixCones61,List.forall_mem_cons]
  exact ⟨six_cone (i:=51) sixAtom3_2_2_1x2_2_1_1_1_1 (by decide) packetSix61x0,
    six_cone (i:=51) sixAtom4_2_2_1x2_2_2_1_1_1 (by decide) packetSix61x1,
    six_cone (i:=51) sixAtom6_4_2x3_2_2_2_2_1 (by decide) packetSix61x2,
    six_cone (i:=51) sixAtom6_4_2x3_3_2_2_1_1 (by decide) packetSix61x2,
    six_cone (i:=51) sixAtom6_4_2x3_3_3_1_1_1 (by decide) packetSix61x2,
    six_cone (i:=51) sixAtom6_3_2_1x2_2_2_2_2_2 (by decide) packetSix61x3,
    six_cone (i:=51) sixAtom4_2_2_1_1x2_2_2_2_1_1 (by decide) packetSix61x4,
    six_cone (i:=51) sixAtom6_4_1x3_3_2_1_1_1 (by decide) packetSix61x5,by simp⟩

#print axioms sixCones61_valid
end
end KiwiLean.S0047.FiniteCore
