import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes010
import KiwiLean.S0047.FiniteDag12Nodes009
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_496_426 : directRimChar [5,1,1,1,1] [2,2,2,2,1] = (6:ℤ) := by
  refine directRimNode (by decide) [([3,1,1,1,1],3),([5,1,1],-3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_124_106,rc12_112_106,by simp⟩
theorem rc12_508_426 : directRimChar [3,1,1,1,1,1,1] [2,2,2,2,1] = (-4:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1,1],-1),([3,1,1,1,1],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_127_106,rc12_124_106,by simp⟩
theorem rc12_510_426 : directRimChar [2,1,1,1,1,1,1,1] [2,2,2,2,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_126_106,by simp⟩
theorem rc12_512_1023 : directRimChar [10] [1,1,1,1,1,1,1,1,1,1] = (1:ℤ) := by
  decide
theorem rc12_656_1023 : directRimChar [5,3,2] [1,1,1,1,1,1,1,1,1,1] = (450:ℤ) := by
  decide
theorem rc12_896_1023 : directRimChar [8,1,1] [1,1,1,1,1,1,1,1,1,1] = (36:ℤ) := by
  decide
theorem rc12_932_1023 : directRimChar [3,3,2,1,1] [1,1,1,1,1,1,1,1,1,1] = (450:ℤ) := by
  decide
theorem rc12_1020_1023 : directRimChar [3,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,1,1,1] = (36:ℤ) := by
  decide
theorem rc12_1022_1023 : directRimChar [2,1,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,1,1,1] = (9:ℤ) := by
  decide
theorem rc12_1023_1023 : directRimChar [1,1,1,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,1,1,1] = (1:ℤ) := by
  decide
theorem rc12_512_1022 : directRimChar [10] [2,1,1,1,1,1,1,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([8],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_128_255,by simp⟩
theorem rc12_528_1022 : directRimChar [5,5] [2,1,1,1,1,1,1,1,1] = (14:ℤ) := by
  refine directRimNode (by decide) [([4,4],14),([5,3],28)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_136_255,rc12_144_255,by simp⟩
end
end KiwiLean.S0047
