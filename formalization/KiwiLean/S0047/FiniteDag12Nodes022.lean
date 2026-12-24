import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes006
import KiwiLean.S0047.FiniteDag12Nodes005
import KiwiLean.S0047.FiniteDag12Nodes009
import KiwiLean.S0047.FiniteDag12Nodes007
import KiwiLean.S0047.FiniteDag12Nodes008
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_496_484 : directRimChar [5,1,1,1,1] [3,3,1,1,1] = (4:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],2),([5,1],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_60,rc12_48_60,by simp⟩
theorem rc12_496_500 : directRimChar [5,1,1,1,1] [3,2,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],-3),([5,1],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_62,rc12_48_62,by simp⟩
theorem rc12_496_506 : directRimChar [5,1,1,1,1] [2,2,1,1,1,1,1] = (-10:ℤ) := by
  refine directRimNode (by decide) [([3,1,1,1,1],-5),([5,1,1],5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_124_126,rc12_112_126,by simp⟩
theorem rc12_508_506 : directRimChar [3,1,1,1,1,1,1] [2,2,1,1,1,1,1] = (4:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1,1],-1),([3,1,1,1,1],-5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_127_126,rc12_124_126,by simp⟩
theorem rc12_510_506 : directRimChar [2,1,1,1,1,1,1,1] [2,2,1,1,1,1,1] = (4:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1],-4)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_126_126,by simp⟩
theorem rc12_496_292 : directRimChar [5,1,1,1,1] [3,3,3] = (-2:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],-1),([5,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_36,rc12_48_36,by simp⟩
theorem rc12_496_420 : directRimChar [5,1,1,1,1] [3,3,2,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],0),([5,1],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_52,rc12_48_52,by simp⟩
theorem rc12_496_468 : directRimChar [5,1,1,1,1] [3,2,2,1,1] = (2:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],1),([5,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_58,rc12_48_58,by simp⟩
theorem rc12_496_490 : directRimChar [5,1,1,1,1] [2,2,2,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([3,1,1,1,1],-1),([5,1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_124_122,rc12_112_122,by simp⟩
theorem rc12_510_490 : directRimChar [2,1,1,1,1,1,1,1] [2,2,2,1,1,1] = (-2:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_126_122,by simp⟩
theorem rc12_448_426 : directRimChar [7,1,1] [2,2,2,2,1] = (-4:ℤ) := by
  refine directRimNode (by decide) [([5,1,1],-3),([7],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_112_106,rc12_64_106,by simp⟩
theorem rc12_496_340 : directRimChar [5,1,1,1,1] [3,2,2,2] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],1),([5,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_42,rc12_48_42,by simp⟩
end
end KiwiLean.S0047
