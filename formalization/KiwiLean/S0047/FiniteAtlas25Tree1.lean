import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas25Data
import KiwiLean.S0047.FiniteAtlas25Tree0

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas25
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node15700x16382 : directEndpoint [3,2,2,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2046 : ℤ) := by
  decide +kernel

theorem node16208x16382 : directEndpoint [5,2,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-3135 : ℤ) := by
  decide +kernel

theorem node13648x16382 : directEndpoint [5,2,2,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2541 : ℤ) := by
  decide +kernel

theorem node62800x65530 : directEndpoint [5,2,2,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (3630 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,1,1,1],-2046),([5,2,2,1,1,1,1,1],-3135),([5,2,2,2,2,1],-2541)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15700x16382,node16208x16382,node13648x16382,by simp⟩

theorem node16164x16382 : directEndpoint [3,3,3,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1925 : ℤ) := by
  decide +kernel

theorem node16272x16382 : directEndpoint [5,3,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2618 : ℤ) := by
  decide +kernel

theorem node15504x16382 : directEndpoint [5,3,3,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2640 : ℤ) := by
  decide +kernel

theorem node64656x65530 : directEndpoint [5,3,3,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],-1925),([5,2,2,1,1,1,1,1],-3135),([5,3,1,1,1,1,1,1],-2618),([5,3,3,1,1,1],-2640)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16382,node16208x16382,node16272x16382,node15504x16382,by simp⟩

theorem node42128x65530 : directEndpoint [5,3,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  decide +kernel

theorem node500880x524244 : directEndpoint [5,3,3,3,2,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (3630 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],3630),([5,3,3,1,1,1,1,1],1232),([5,3,3,3,2],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x65530,node64656x65530,node42128x65530,by simp⟩

theorem node62792x65530 : directEndpoint [4,3,2,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (11264 : ℤ) := by
  decide +kernel

theorem node16264x16382 : directEndpoint [4,4,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1596 : ℤ) := by
  decide +kernel

theorem node15888x16382 : directEndpoint [5,5,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (154 : ℤ) := by
  decide +kernel

theorem node65040x65530 : directEndpoint [5,5,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1176 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1,1],-1596),([5,3,1,1,1,1,1,1],-2618),([5,5,1,1,1,1],154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16264x16382,node16272x16382,node15888x16382,by simp⟩

theorem node10888x16382 : directEndpoint [4,4,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1650 : ℤ) := by
  decide +kernel

theorem node10896x16382 : directEndpoint [5,3,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1925 : ℤ) := by
  decide +kernel

theorem node14864x16382 : directEndpoint [5,5,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (1925 : ℤ) := by
  decide +kernel

theorem node10768x16382 : directEndpoint [5,5,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (1650 : ℤ) := by
  decide +kernel

theorem node43536x65530 : directEndpoint [5,5,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-550 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],-1650),([5,3,2,2,2],-1925),([5,5,2,1,1],1925),([5,5,2,2],1650)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x16382,node10896x16382,node14864x16382,node10768x16382,by simp⟩

theorem node502288x524244 : directEndpoint [5,5,2,2,2,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-9360 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,1,1,1],11264),([5,2,2,2,2,1,1,1],3630),([5,5,1,1,1,1,1,1],-1176),([5,5,2,2,2],-550)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62792x65530,node62800x65530,node65040x65530,node43536x65530,by simp⟩

theorem node57872x65530 : directEndpoint [5,5,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  decide +kernel

theorem node516624x524244 : directEndpoint [5,5,4,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1176 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],1232),([5,5,1,1,1,1,1,1],-1176),([5,5,4,1,1],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65530,node65040x65530,node57872x65530,by simp⟩

theorem node336400x524244 : directEndpoint [5,5,4,3,2] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1914 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],1232),([5,5,2,2,2],-550),([5,5,4,1,1],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65530,node43536x65530,node57872x65530,by simp⟩

theorem node4006416x4193956 : directEndpoint [5,5,4,3,2,1,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4992 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],3630),([5,5,2,2,2,1,1,1],-9360),([5,5,4,1,1,1,1,1],-1176),([5,5,4,3,2],-1914)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x524244,node502288x524244,node516624x524244,node336400x524244,by simp⟩

theorem node65152x65530 : directEndpoint [8,2,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2310 : ℤ) := by
  decide +kernel

theorem node43648x65530 : directEndpoint [8,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1176 : ℤ) := by
  decide +kernel

theorem node502400x524244 : directEndpoint [8,2,2,2,2,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],3630),([8,2,1,1,1,1,1,1],-2310),([8,2,2,2,2],-1176)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x65530,node65152x65530,node43648x65530,by simp⟩

theorem node58496x65530 : directEndpoint [8,3,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  decide +kernel

theorem node517248x524244 : directEndpoint [8,3,3,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4774 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],1232),([8,2,1,1,1,1,1,1],-2310),([8,3,3,1,1],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65530,node65152x65530,node58496x65530,by simp⟩

theorem node337024x524244 : directEndpoint [8,3,3,3,2] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1176 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],1232),([8,2,2,2,2],-1176),([8,3,3,1,1],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65530,node43648x65530,node58496x65530,by simp⟩

theorem node4007040x4193956 : directEndpoint [8,3,3,3,2,1,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2176 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],3630),([8,2,2,2,2,1,1,1],144),([8,3,3,1,1,1,1,1],4774),([8,3,3,3,2],-1176)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x524244,node502400x524244,node517248x524244,node337024x524244,by simp⟩

theorem node61568x65530 : directEndpoint [8,5,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (3630 : ℤ) := by
  decide +kernel

theorem node520320x524244 : directEndpoint [8,5,1,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1,1],-1176),([8,2,1,1,1,1,1,1],-2310),([8,5,1,1,1],3630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65040x65530,node65152x65530,node61568x65530,by simp⟩

theorem node53376x65530 : directEndpoint [8,5,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (11264 : ℤ) := by
  decide +kernel

theorem node348288x524244 : directEndpoint [8,5,2,2,2] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-9360 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],-550),([8,2,2,2,2],-1176),([8,5,1,1,1],3630),([8,5,2,1],11264)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x65530,node43648x65530,node61568x65530,node53376x65530,by simp⟩

theorem node4018304x4193956 : directEndpoint [8,5,2,2,2,1,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-18432 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,1,1,1],-9360),([8,2,2,2,2,1,1,1],144),([8,5,1,1,1,1,1,1],144),([8,5,2,2,2],-9360)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node502288x524244,node502400x524244,node520320x524244,node348288x524244,by simp⟩

theorem node462976x524244 : directEndpoint [8,5,4,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (3630 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],1232),([8,3,3,1,1],1232),([8,5,1,1,1],3630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65530,node58496x65530,node61568x65530,by simp⟩

theorem node4132992x4193956 : directEndpoint [8,5,4,1,1,1,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2176 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],-1176),([8,3,3,1,1,1,1,1],4774),([8,5,1,1,1,1,1,1],144),([8,5,4,1,1],3630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x524244,node517248x524244,node520320x524244,node462976x524244,by simp⟩

theorem node2691200x4193956 : directEndpoint [8,5,4,3,2] [3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4992 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-1914),([8,3,3,3,2],-1176),([8,5,2,2,2],-9360),([8,5,4,1,1],3630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x524244,node337024x524244,node348288x524244,node462976x524244,by simp⟩

theorem node32051328x33551652 : directEndpoint [8,5,4,3,2,1,1,1] [3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (32768 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,1,1,1],4992),([8,3,3,3,2,1,1,1],-2176),([8,5,2,2,2,1,1,1],-18432),([8,5,4,1,1,1,1,1],-2176),([8,5,4,3,2],4992)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4006416x4193956,node4007040x4193956,node4018304x4193956,node4132992x4193956,node2691200x4193956,by simp⟩

theorem pass33551652 : sourceCheck [3,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node32051328x33551652]
  decide +kernel

#print axioms pass33551652
end
end KiwiLean.S0047.FiniteAtlas25
