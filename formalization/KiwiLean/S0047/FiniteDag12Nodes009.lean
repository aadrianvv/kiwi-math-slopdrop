import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes002
import KiwiLean.S0047.FiniteDag12Nodes003
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_64_126 : directRimChar [7] [2,1,1,1,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([5],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_16_31,by simp⟩
theorem rc12_72_126 : directRimChar [4,3] [2,1,1,1,1,1] = (4:ℤ) := by
  refine directRimNode (by decide) [([4,1],4)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_24_31,by simp⟩
theorem rc12_96_126 : directRimChar [6,1] [2,1,1,1,1,1] = (4:ℤ) := by
  refine directRimNode (by decide) [([4,1],4)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_24_31,by simp⟩
theorem rc12_112_126 : directRimChar [5,1,1] [2,1,1,1,1,1] = (5:ℤ) := by
  refine directRimNode (by decide) [([3,1,1],6),([5],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_28_31,rc12_16_31,by simp⟩
theorem rc12_124_126 : directRimChar [3,1,1,1,1] [2,1,1,1,1,1] = (-5:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1],1),([3,1,1],6)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_31_31,rc12_28_31,by simp⟩
theorem rc12_126_126 : directRimChar [2,1,1,1,1,1] [2,1,1,1,1,1] = (-4:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1],4)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_30_31,by simp⟩
theorem rc12_127_126 : directRimChar [1,1,1,1,1,1,1] [2,1,1,1,1,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_31_31,by simp⟩
theorem rc12_112_122 : directRimChar [5,1,1] [2,2,1,1,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([3,1,1],0),([5],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_28_30,rc12_16_30,by simp⟩
theorem rc12_124_122 : directRimChar [3,1,1,1,1] [2,2,1,1,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1],-1),([3,1,1],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_31_30,rc12_28_30,by simp⟩
theorem rc12_126_122 : directRimChar [2,1,1,1,1,1] [2,2,1,1,1] = (2:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1],-2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_30_30,by simp⟩
theorem rc12_64_106 : directRimChar [7] [2,2,2,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([5],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_16_26,by simp⟩
theorem rc12_112_106 : directRimChar [5,1,1] [2,2,2,1] = (-3:ℤ) := by
  refine directRimNode (by decide) [([3,1,1],-2),([5],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_28_26,rc12_16_26,by simp⟩
end
end KiwiLean.S0047
