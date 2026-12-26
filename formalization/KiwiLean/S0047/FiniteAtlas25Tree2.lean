import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas25Data
import KiwiLean.S0047.FiniteAtlas25Tree1

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas25
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node7850x8186 : directEndpoint [2,2,2,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (104 : ℤ) := by
  decide +kernel

theorem node8144x8186 : directEndpoint [5,2,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-21 : ℤ) := by
  decide +kernel

theorem node5456x8186 : directEndpoint [5,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem node62800x65492 : directEndpoint [5,2,2,2,2,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1] = (48 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1,1],104),([5,2,1,1,1,1,1,1],-21),([5,2,2,2,2],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7850x8186,node8144x8186,node5456x8186,by simp⟩

theorem node7312x8186 : directEndpoint [5,3,3,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  decide +kernel

theorem node64656x65492 : directEndpoint [5,3,3,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1] = (-91 : ℤ) := by
  refine certified_endpoint [([5,2,1,1,1,1,1,1],-21),([5,3,3,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8144x8186,node7312x8186,by simp⟩

theorem node42128x65492 : directEndpoint [5,3,3,3,2] [3,2,2,1,1,1,1,1,1,1,1,1] = (77 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],-35),([5,3,3,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8186,node7312x8186,by simp⟩

theorem node500880x523940 : directEndpoint [5,3,3,3,2,1,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (216 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],48),([5,3,3,1,1,1,1,1],-91),([5,3,3,3,2],77)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x65492,node64656x65492,node42128x65492,by simp⟩

theorem node8136x8186 : directEndpoint [4,3,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (112 : ℤ) := by
  decide +kernel

theorem node5448x8186 : directEndpoint [4,3,2,2,2] [2,2,1,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem node62792x65492 : directEndpoint [4,3,2,2,2,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1] = (128 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1,1],104),([4,3,1,1,1,1,1,1],112),([4,3,2,2,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7850x8186,node8136x8186,node5448x8186,by simp⟩

theorem node7696x8186 : directEndpoint [5,5,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem node65040x65492 : directEndpoint [5,5,1,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],112),([5,2,1,1,1,1,1,1],-21),([5,5,1,1,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8186,node8144x8186,node7696x8186,by simp⟩

theorem node6672x8186 : directEndpoint [5,5,2,1] [2,2,1,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem node43536x65492 : directEndpoint [5,5,2,2,2] [3,2,2,1,1,1,1,1,1,1,1,1] = (-310 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2],120),([5,2,2,2,2],-35),([5,5,1,1,1],-35),([5,5,2,1],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5448x8186,node5456x8186,node7696x8186,node6672x8186,by simp⟩

theorem node502288x523940 : directEndpoint [5,5,2,2,2,1,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (-558 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,1,1,1],128),([5,2,2,2,2,1,1,1],48),([5,5,1,1,1,1,1,1],-168),([5,5,2,2,2],-310)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62792x65492,node62800x65492,node65040x65492,node43536x65492,by simp⟩

theorem node57872x65492 : directEndpoint [5,5,4,1,1] [3,2,2,1,1,1,1,1,1,1,1,1] = (77 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],-112),([5,5,1,1,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8186,node7696x8186,by simp⟩

theorem node516624x523940 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-91),([5,5,1,1,1,1,1,1],-168),([5,5,4,1,1],77)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65492,node65040x65492,node57872x65492,by simp⟩

theorem node336400x523940 : directEndpoint [5,5,4,3,2] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (156 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],77),([5,5,2,2,2],-310),([5,5,4,1,1],77)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65492,node43536x65492,node57872x65492,by simp⟩

theorem node4006416x4191524 : directEndpoint [5,5,4,3,2,1,1,1] [3,3,3,2,2,1,1,1,1,1,1,1,1,1] = (498 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],216),([5,5,2,2,2,1,1,1],-558),([5,5,4,1,1,1,1,1],0),([5,5,4,3,2],156)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x523940,node502288x523940,node516624x523940,node336400x523940,by simp⟩

theorem node7808x8186 : directEndpoint [8,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-21 : ℤ) := by
  decide +kernel

theorem node65152x65492 : directEndpoint [8,2,1,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  refine certified_endpoint [([5,2,1,1,1,1,1,1],-21),([8,2,1,1,1],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8144x8186,node7808x8186,by simp⟩

theorem node6784x8186 : directEndpoint [8,2,2,1] [2,2,1,1,1,1,1,1,1,1,1] = (112 : ℤ) := by
  decide +kernel

theorem node43648x65492 : directEndpoint [8,2,2,2,2] [3,2,2,1,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],-35),([8,2,1,1,1],-21),([8,2,2,1],112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8186,node7808x8186,node6784x8186,by simp⟩

theorem node502400x523940 : directEndpoint [8,2,2,2,2,1,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (-162 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],48),([8,2,1,1,1,1,1,1],-42),([8,2,2,2,2],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x65492,node65152x65492,node43648x65492,by simp⟩

theorem node58496x65492 : directEndpoint [8,3,3,1,1] [3,2,2,1,1,1,1,1,1,1,1,1] = (-91 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],-112),([8,2,1,1,1],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8186,node7808x8186,by simp⟩

theorem node517248x523940 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-91),([8,2,1,1,1,1,1,1],-42),([8,3,3,1,1],-91)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65492,node65152x65492,node58496x65492,by simp⟩

theorem node337024x523940 : directEndpoint [8,3,3,3,2] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],77),([8,2,2,2,2],-168),([8,3,3,1,1],-91)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65492,node43648x65492,node58496x65492,by simp⟩

theorem node4007040x4191524 : directEndpoint [8,3,3,3,2,1,1,1] [3,3,3,2,2,1,1,1,1,1,1,1,1,1] = (194 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],216),([8,2,2,2,2,1,1,1],-162),([8,3,3,1,1,1,1,1],-140),([8,3,3,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x523940,node502400x523940,node517248x523940,node337024x523940,by simp⟩

theorem node4224x8186 : directEndpoint [8,5] [2,2,1,1,1,1,1,1,1,1,1] = (104 : ℤ) := by
  decide +kernel

theorem node61568x65492 : directEndpoint [8,5,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1] = (48 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1],-35),([8,2,1,1,1],-21),([8,5],104)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7696x8186,node7808x8186,node4224x8186,by simp⟩

theorem node520320x523940 : directEndpoint [8,5,1,1,1,1,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (-162 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1,1],-168),([8,2,1,1,1,1,1,1],-42),([8,5,1,1,1],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65040x65492,node65152x65492,node61568x65492,by simp⟩

theorem node53376x65492 : directEndpoint [8,5,2,1] [3,2,2,1,1,1,1,1,1,1,1,1] = (128 : ℤ) := by
  decide +kernel

theorem node348288x523940 : directEndpoint [8,5,2,2,2] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (-558 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],-310),([8,2,2,2,2],-168),([8,5,1,1,1],48),([8,5,2,1],128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x65492,node43648x65492,node61568x65492,node53376x65492,by simp⟩

theorem node4018304x4191524 : directEndpoint [8,5,2,2,2,1,1,1] [3,3,3,2,2,1,1,1,1,1,1,1,1,1] = (-1440 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,1,1,1],-558),([8,2,2,2,2,1,1,1],-162),([8,5,1,1,1,1,1,1],-162),([8,5,2,2,2],-558)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node502288x523940,node502400x523940,node520320x523940,node348288x523940,by simp⟩

theorem node462976x523940 : directEndpoint [8,5,4,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (216 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],77),([8,3,3,1,1],-91),([8,5,1,1,1],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65492,node58496x65492,node61568x65492,by simp⟩

theorem node4132992x4191524 : directEndpoint [8,5,4,1,1,1,1,1] [3,3,3,2,2,1,1,1,1,1,1,1,1,1] = (194 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],0),([8,3,3,1,1,1,1,1],-140),([8,5,1,1,1,1,1,1],-162),([8,5,4,1,1],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x523940,node517248x523940,node520320x523940,node462976x523940,by simp⟩

theorem node2691200x4191524 : directEndpoint [8,5,4,3,2] [3,3,3,2,2,1,1,1,1,1,1,1,1,1] = (498 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],156),([8,3,3,3,2],0),([8,5,2,2,2],-558),([8,5,4,1,1],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x523940,node337024x523940,node348288x523940,node462976x523940,by simp⟩

theorem node32051328x33532196 : directEndpoint [8,5,4,3,2,1,1,1] [3,3,3,3,2,2,1,1,1,1,1,1,1,1,1] = (2048 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,1,1,1],498),([8,3,3,3,2,1,1,1],194),([8,5,2,2,2,1,1,1],-1440),([8,5,4,1,1,1,1,1],194),([8,5,4,3,2],498)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4006416x4191524,node4007040x4191524,node4018304x4191524,node4132992x4191524,node2691200x4191524,by simp⟩

theorem pass33532196 : sourceCheck [3,3,3,3,2,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node32051328x33532196]
  decide +kernel

#print axioms pass33532196
end
end KiwiLean.S0047.FiniteAtlas25
