import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes020
import KiwiLean.S0047.FiniteDag12Nodes023
import KiwiLean.S0047.FiniteDag12Nodes033
import KiwiLean.S0047.FiniteDag12Nodes034
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_4094_2728 : directRimChar [2,1,1,1,1,1,1,1,1,1,1] [4,2,2,2,2] = (1:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_254_170,by simp⟩
theorem rc12_4094_3412 : directRimChar [2,1,1,1,1,1,1,1,1,1,1] [3,2,2,2,2,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1,1],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_510_426,by simp⟩
theorem rc12_4094_3754 : directRimChar [2,1,1,1,1,1,1,1,1,1,1] [2,2,2,2,2,1,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_1022_938,by simp⟩
theorem rc12_2080_2730 : directRimChar [6,6] [2,2,2,2,2,2] = (20:ℤ) := by
  refine directRimNode (by decide) [([5,5],-10),([6,4],10)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_528_682,rc12_544_682,by simp⟩
theorem rc12_2112_2730 : directRimChar [7,5] [2,2,2,2,2,2] = (-15:ℤ) := by
  refine directRimNode (by decide) [([5,5],-10),([7,3],-5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_528_682,rc12_576_682,by simp⟩
theorem rc12_2176_2730 : directRimChar [8,4] [2,2,2,2,2,2] = (15:ℤ) := by
  refine directRimNode (by decide) [([6,4],10),([8,2],5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_544_682,rc12_640_682,by simp⟩
theorem rc12_2304_2730 : directRimChar [9,3] [2,2,2,2,2,2] = (-6:ℤ) := by
  refine directRimNode (by decide) [([7,3],-5),([9,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_576_682,rc12_768_682,by simp⟩
theorem rc12_2730_2730 : directRimChar [2,2,2,2,2,2] [2,2,2,2,2,2] = (20:ℤ) := by
  refine directRimNode (by decide) [([2,2,2,2,1,1],-10),([2,2,2,2,2],10)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_938_682,rc12_682_682,by simp⟩
theorem rc12_3584_2730 : directRimChar [10,1,1] [2,2,2,2,2,2] = (-5:ℤ) := by
  refine directRimNode (by decide) [([8,1,1],-4),([10],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_896_682,rc12_512_682,by simp⟩
theorem rc12_3728_2730 : directRimChar [5,3,2,1,1] [2,2,2,2,2,2] = (20:ℤ) := by
  refine directRimNode (by decide) [([3,3,2,1,1],10),([5,3,2],-10)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_932_682,rc12_656_682,by simp⟩
theorem rc12_3754_2730 : directRimChar [2,2,2,2,2,1,1] [2,2,2,2,2,2] = (-15:ℤ) := by
  refine directRimNode (by decide) [([2,2,2,1,1,1,1],5),([2,2,2,2,2],10)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_1002_682,rc12_682_682,by simp⟩
theorem rc12_3840_2730 : directRimChar [9,1,1,1] [2,2,2,2,2,2] = (5:ℤ) := by
  refine directRimNode (by decide) [([7,1,1,1],4),([9,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_960_682,rc12_768_682,by simp⟩
end
end KiwiLean.S0047
