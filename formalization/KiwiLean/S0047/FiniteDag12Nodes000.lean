import KiwiLean.S0047.DirectRimNode
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_0_0 : directRimChar [] [] = (1:ℤ) := by
  decide
theorem rc12_1_1 : directRimChar [1] [1] = (1:ℤ) := by
  decide
theorem rc12_2_3 : directRimChar [2] [1,1] = (1:ℤ) := by
  decide
theorem rc12_3_3 : directRimChar [1,1] [1,1] = (1:ℤ) := by
  decide
theorem rc12_2_2 : directRimChar [2] [2] = (1:ℤ) := by
  refine directRimNode (by decide) [([],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_0_0,by simp⟩
theorem rc12_3_2 : directRimChar [1,1] [2] = (-1:ℤ) := by
  refine directRimNode (by decide) [([],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_0_0,by simp⟩
theorem rc12_4_7 : directRimChar [3] [1,1,1] = (1:ℤ) := by
  decide
theorem rc12_6_7 : directRimChar [2,1] [1,1,1] = (2:ℤ) := by
  decide
theorem rc12_7_7 : directRimChar [1,1,1] [1,1,1] = (1:ℤ) := by
  decide
theorem rc12_4_6 : directRimChar [3] [2,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_1_1,by simp⟩
theorem rc12_6_4 : directRimChar [2,1] [3] = (-1:ℤ) := by
  refine directRimNode (by decide) [([],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_0_0,by simp⟩
theorem rc12_6_6 : directRimChar [2,1] [2,1] = (0:ℤ) := by
  refine directRimNode (by decide) [] _ (by decide) ?_
  simp
end
end KiwiLean.S0047
