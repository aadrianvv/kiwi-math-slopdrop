import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes006
import KiwiLean.S0047.FiniteDag12Nodes003
import KiwiLean.S0047.FiniteDag12Nodes002
import KiwiLean.S0047.FiniteDag12Nodes007
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_255_250 : directRimChar [1,1,1,1,1,1,1,1] [2,2,1,1,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_63_62,by simp⟩
theorem rc12_128_234 : directRimChar [8] [2,2,2,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([6],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_32_58,by simp⟩
theorem rc12_136_234 : directRimChar [4,4] [2,2,2,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([3,3],1),([4,2],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_36_58,rc12_40_58,by simp⟩
theorem rc12_144_164 : directRimChar [5,3] [3,3,2] = (1:ℤ) := by
  refine directRimNode (by decide) [([5],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_16_20,by simp⟩
theorem rc12_144_168 : directRimChar [5,3] [4,2,2] = (-2:ℤ) := by
  refine directRimNode (by decide) [([2,2],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_10_10,by simp⟩
theorem rc12_144_212 : directRimChar [5,3] [3,2,2,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([5],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_16_26,by simp⟩
theorem rc12_144_234 : directRimChar [5,3] [2,2,2,1,1] = (2:ℤ) := by
  refine directRimNode (by decide) [([3,3],1),([5,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_36_58,rc12_48_58,by simp⟩
theorem rc12_160_234 : directRimChar [6,2] [2,2,2,1,1] = (2:ℤ) := by
  refine directRimNode (by decide) [([4,2],1),([6],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_40_58,rc12_32_58,by simp⟩
theorem rc12_164_234 : directRimChar [3,3,2] [2,2,2,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,2,2],1),([3,3],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_42_58,rc12_36_58,by simp⟩
theorem rc12_168_234 : directRimChar [4,2,2] [2,2,2,1,1] = (4:ℤ) := by
  refine directRimNode (by decide) [([2,2,2],1),([4,1,1],-2),([4,2],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_42_58,rc12_56_58,rc12_40_58,by simp⟩
theorem rc12_170_234 : directRimChar [2,2,2,2] [2,2,2,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,2,1,1],1),([2,2,2],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_58_58,rc12_42_58,by simp⟩
theorem rc12_192_234 : directRimChar [7,1] [2,2,2,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([5,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_48_58,by simp⟩
end
end KiwiLean.S0047
