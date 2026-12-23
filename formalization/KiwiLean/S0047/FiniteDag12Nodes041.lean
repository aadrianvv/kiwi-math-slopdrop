import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes020
import KiwiLean.S0047.FiniteDag12Nodes021
import KiwiLean.S0047.FiniteDag12Nodes023
import KiwiLean.S0047.FiniteDag12Nodes000
import KiwiLean.S0047.FiniteDag12Nodes004
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_4094_4095 : directRimChar [2,1,1,1,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,1,1,1,1,1] = (11:ℤ) := by
  decide
theorem rc12_2080_4092 : directRimChar [6,6] [3,1,1,1,1,1,1,1,1,1] = (6:ℤ) := by
  refine directRimNode (by decide) [([5,4],42),([6,3],48)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_272_511,rc12_288_511,by simp⟩
theorem rc12_2304_4092 : directRimChar [9,3] [3,1,1,1,1,1,1,1,1,1] = (49:ℤ) := by
  refine directRimNode (by decide) [([6,3],48),([9],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_288_511,rc12_256_511,by simp⟩
theorem rc12_3584_4092 : directRimChar [10,1,1] [3,1,1,1,1,1,1,1,1,1] = (28:ℤ) := by
  refine directRimNode (by decide) [([7,1,1],28)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_448_511,by simp⟩
theorem rc12_3584_4094 : directRimChar [10,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (35:ℤ) := by
  refine directRimNode (by decide) [([8,1,1],36),([10],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_896_1023,rc12_512_1023,by simp⟩
theorem rc12_3728_2048 : directRimChar [5,3,2,1,1] [12] = (0:ℤ) := by
  refine directRimNode (by decide) [] _ (by decide) ?_
  simp
theorem rc12_3728_3072 : directRimChar [5,3,2,1,1] [11,1] = (0:ℤ) := by
  refine directRimNode (by decide) [] _ (by decide) ?_
  simp
theorem rc12_3728_3584 : directRimChar [5,3,2,1,1] [10,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [] _ (by decide) ?_
  simp
theorem rc12_3728_3840 : directRimChar [5,3,2,1,1] [9,1,1,1] = (2:ℤ) := by
  refine directRimNode (by decide) [([2,1],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_6_7,by simp⟩
theorem rc12_3728_3968 : directRimChar [5,3,2,1,1] [8,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [] _ (by decide) ?_
  simp
theorem rc12_3728_4032 : directRimChar [5,3,2,1,1] [7,1,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [] _ (by decide) ?_
  simp
theorem rc12_3728_4064 : directRimChar [5,3,2,1,1] [6,1,1,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],5),([5,1],5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_63,rc12_48_63,by simp⟩
end
end KiwiLean.S0047
