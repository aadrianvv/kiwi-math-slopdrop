import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes004
import KiwiLean.S0047.FiniteDag12Nodes001
import KiwiLean.S0047.FiniteDag12Nodes003
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_212_254 : directRimChar [3,2,2,1] [2,1,1,1,1,1,1] = (-10:ℤ) := by
  refine directRimNode (by decide) [([3,1,1,1],10)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_60_63,by simp⟩
theorem rc12_224_254 : directRimChar [6,1,1] [2,1,1,1,1,1,1] = (9:ℤ) := by
  refine directRimNode (by decide) [([4,1,1],10),([6],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_56_63,rc12_32_63,by simp⟩
theorem rc12_228_254 : directRimChar [3,3,1,1] [2,1,1,1,1,1,1] = (-4:ℤ) := by
  refine directRimNode (by decide) [([2,2,1,1],9),([3,1,1,1],10),([3,3],5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_58_63,rc12_60_63,rc12_36_63,by simp⟩
theorem rc12_234_248 : directRimChar [2,2,2,1,1] [4,1,1,1,1] = (2:ℤ) := by
  refine directRimNode (by decide) [([2,2],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_10_15,by simp⟩
theorem rc12_234_252 : directRimChar [2,2,2,1,1] [3,1,1,1,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_31_31,by simp⟩
theorem rc12_234_254 : directRimChar [2,2,2,1,1] [2,1,1,1,1,1,1] = (-10:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],5),([2,2,2],5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_63,rc12_42_63,by simp⟩
theorem rc12_240_254 : directRimChar [5,1,1,1] [2,1,1,1,1,1,1] = (5:ℤ) := by
  refine directRimNode (by decide) [([3,1,1,1],10),([5,1],5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_60_63,rc12_48_63,by simp⟩
theorem rc12_244_254 : directRimChar [3,2,1,1,1] [2,1,1,1,1,1,1] = (-16:ℤ) := by
  refine directRimNode (by decide) [([3,2,1],16)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_52_63,by simp⟩
theorem rc12_248_254 : directRimChar [4,1,1,1,1] [2,1,1,1,1,1,1] = (-5:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],5),([4,1,1],10)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_63,rc12_56_63,by simp⟩
theorem rc12_250_254 : directRimChar [2,2,1,1,1,1] [2,1,1,1,1,1,1] = (-10:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1],1),([2,2,1,1],9)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_63_63,rc12_58_63,by simp⟩
theorem rc12_252_254 : directRimChar [3,1,1,1,1,1] [2,1,1,1,1,1,1] = (-9:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1],1),([3,1,1,1],10)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_63_63,rc12_60_63,by simp⟩
theorem rc12_254_248 : directRimChar [2,1,1,1,1,1,1] [4,1,1,1,1] = (-3:ℤ) := by
  refine directRimNode (by decide) [([2,1,1],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_14_15,by simp⟩
end
end KiwiLean.S0047
