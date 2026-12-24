import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes004
import KiwiLean.S0047.FiniteDag12Nodes008
import KiwiLean.S0047.FiniteDag12Nodes009
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_288_511 : directRimChar [6,3] [1,1,1,1,1,1,1,1,1] = (48:ℤ) := by
  decide
theorem rc12_448_511 : directRimChar [7,1,1] [1,1,1,1,1,1,1,1,1] = (28:ℤ) := by
  decide
theorem rc12_496_511 : directRimChar [5,1,1,1,1] [1,1,1,1,1,1,1,1,1] = (70:ℤ) := by
  decide
theorem rc12_506_511 : directRimChar [2,2,1,1,1,1,1] [1,1,1,1,1,1,1,1,1] = (27:ℤ) := by
  decide
theorem rc12_508_511 : directRimChar [3,1,1,1,1,1,1] [1,1,1,1,1,1,1,1,1] = (28:ℤ) := by
  decide
theorem rc12_510_511 : directRimChar [2,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,1,1] = (8:ℤ) := by
  decide
theorem rc12_496_508 : directRimChar [5,1,1,1,1] [3,1,1,1,1,1,1] = (10:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],5),([5,1],5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_63,rc12_48_63,by simp⟩
theorem rc12_496_510 : directRimChar [5,1,1,1,1] [2,1,1,1,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([3,1,1,1,1],15),([5,1,1],15)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_124_127,rc12_112_127,by simp⟩
theorem rc12_510_508 : directRimChar [2,1,1,1,1,1,1,1] [3,1,1,1,1,1,1] = (5:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_63,by simp⟩
theorem rc12_256_506 : directRimChar [9] [2,2,1,1,1,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([7],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_64_126,by simp⟩
theorem rc12_288_506 : directRimChar [6,3] [2,2,1,1,1,1,1] = (8:ℤ) := by
  refine directRimNode (by decide) [([4,3],4),([6,1],4)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_72_126,rc12_96_126,by simp⟩
theorem rc12_448_506 : directRimChar [7,1,1] [2,2,1,1,1,1,1] = (4:ℤ) := by
  refine directRimNode (by decide) [([5,1,1],5),([7],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_112_126,rc12_64_126,by simp⟩
end
end KiwiLean.S0047
