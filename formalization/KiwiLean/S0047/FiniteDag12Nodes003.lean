import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes000
import KiwiLean.S0047.FiniteDag12Nodes001
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_31_31 : directRimChar [1,1,1,1,1] [1,1,1,1,1] = (1:ℤ) := by
  decide
theorem rc12_16_28 : directRimChar [5] [3,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([2],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_2_3,by simp⟩
theorem rc12_16_30 : directRimChar [5] [2,1,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([3],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_4_7,by simp⟩
theorem rc12_28_30 : directRimChar [3,1,1] [2,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([1,1,1],1),([3],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_7_7,rc12_4_7,by simp⟩
theorem rc12_30_30 : directRimChar [2,1,1,1] [2,1,1,1] = (-2:ℤ) := by
  refine directRimNode (by decide) [([2,1],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_6_7,by simp⟩
theorem rc12_31_28 : directRimChar [1,1,1,1,1] [3,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_3_3,by simp⟩
theorem rc12_31_30 : directRimChar [1,1,1,1,1] [2,1,1,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_7_7,by simp⟩
theorem rc12_16_20 : directRimChar [5] [3,2] = (1:ℤ) := by
  refine directRimNode (by decide) [([2],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_2_2,by simp⟩
theorem rc12_16_26 : directRimChar [5] [2,2,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([3],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_4_6,by simp⟩
theorem rc12_28_26 : directRimChar [3,1,1] [2,2,1] = (-2:ℤ) := by
  refine directRimNode (by decide) [([1,1,1],-1),([3],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_7_6,rc12_4_6,by simp⟩
theorem rc12_30_26 : directRimChar [2,1,1,1] [2,2,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,1],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_6_6,by simp⟩
theorem rc12_31_20 : directRimChar [1,1,1,1,1] [3,2] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_3_2,by simp⟩
end
end KiwiLean.S0047
