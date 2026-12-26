import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas25Data
import KiwiLean.S0047.FiniteAtlas25Tree2

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas25
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node7850x8188 : directEndpoint [2,2,2,2,2,1,1,1] [3,1,1,1,1,1,1,1,1,1,1] = (77 : ℤ) := by
  decide +kernel

theorem node8144x8188 : directEndpoint [5,2,1,1,1,1,1,1] [3,1,1,1,1,1,1,1,1,1,1] = (483 : ℤ) := by
  decide +kernel

theorem node5456x8188 : directEndpoint [5,2,2,2,2] [3,1,1,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem node62800x65508 : directEndpoint [5,2,2,2,2,1,1,1] [3,3,1,1,1,1,1,1,1,1,1,1] = (525 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1,1],77),([5,2,1,1,1,1,1,1],483),([5,2,2,2,2],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7850x8188,node8144x8188,node5456x8188,by simp⟩

theorem node64656x65508 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1,1,1] = (-931 : ℤ) := by
  decide +kernel

theorem node42128x65508 : directEndpoint [5,3,3,3,2] [3,3,1,1,1,1,1,1,1,1,1,1] = (413 : ℤ) := by
  decide +kernel

theorem node500880x524068 : directEndpoint [5,3,3,3,2,1,1,1] [3,3,3,1,1,1,1,1,1,1,1,1,1] = (1869 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],525),([5,3,3,1,1,1,1,1],-931),([5,3,3,3,2],413)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x65508,node64656x65508,node42128x65508,by simp⟩

theorem node8136x8188 : directEndpoint [4,3,1,1,1,1,1,1] [3,1,1,1,1,1,1,1,1,1,1] = (490 : ℤ) := by
  decide +kernel

theorem node5448x8188 : directEndpoint [4,3,2,2,2] [3,1,1,1,1,1,1,1,1,1,1] = (-285 : ℤ) := by
  decide +kernel

theorem node62792x65508 : directEndpoint [4,3,2,2,2,1,1,1] [3,3,1,1,1,1,1,1,1,1,1,1] = (128 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1,1],77),([4,3,1,1,1,1,1,1],490),([4,3,2,2,2],-285)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7850x8188,node8136x8188,node5448x8188,by simp⟩

theorem node7696x8188 : directEndpoint [5,5,1,1,1] [3,1,1,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem node65040x65508 : directEndpoint [5,5,1,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],490),([5,2,1,1,1,1,1,1],483),([5,5,1,1,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8188,node8144x8188,node7696x8188,by simp⟩

theorem node43536x65508 : directEndpoint [5,5,2,2,2] [3,3,1,1,1,1,1,1,1,1,1,1] = (500 : ℤ) := by
  decide +kernel

theorem node502288x524068 : directEndpoint [5,5,2,2,2,1,1,1] [3,3,3,1,1,1,1,1,1,1,1,1,1] = (855 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,1,1,1],128),([5,2,2,2,2,1,1,1],525),([5,5,1,1,1,1,1,1],-42),([5,5,2,2,2],500)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62792x65508,node62800x65508,node65040x65508,node43536x65508,by simp⟩

theorem node57872x65508 : directEndpoint [5,5,4,1,1] [3,3,1,1,1,1,1,1,1,1,1,1] = (413 : ℤ) := by
  decide +kernel

theorem node516624x524068 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,3,1,1,1,1,1,1,1,1,1,1] = (1302 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-931),([5,5,1,1,1,1,1,1],-42),([5,5,4,1,1],413)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65508,node65040x65508,node57872x65508,by simp⟩

theorem node336400x524068 : directEndpoint [5,5,4,3,2] [3,3,3,1,1,1,1,1,1,1,1,1,1] = (-1326 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],413),([5,5,2,2,2],500),([5,5,4,1,1],413)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65508,node43536x65508,node57872x65508,by simp⟩

theorem node4006416x4192548 : directEndpoint [5,5,4,3,2,1,1,1] [3,3,3,3,1,1,1,1,1,1,1,1,1,1] = (-5352 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],1869),([5,5,2,2,2,1,1,1],855),([5,5,4,1,1,1,1,1],1302),([5,5,4,3,2],-1326)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x524068,node502288x524068,node516624x524068,node336400x524068,by simp⟩

theorem node65152x65508 : directEndpoint [8,2,1,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1,1,1] = (966 : ℤ) := by
  decide +kernel

theorem node43648x65508 : directEndpoint [8,2,2,2,2] [3,3,1,1,1,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  decide +kernel

theorem node502400x524068 : directEndpoint [8,2,2,2,2,1,1,1] [3,3,3,1,1,1,1,1,1,1,1,1,1] = (1449 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],525),([8,2,1,1,1,1,1,1],966),([8,2,2,2,2],-42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x65508,node65152x65508,node43648x65508,by simp⟩

theorem node58496x65508 : directEndpoint [8,3,3,1,1] [3,3,1,1,1,1,1,1,1,1,1,1] = (-931 : ℤ) := by
  decide +kernel

theorem node517248x524068 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,3,1,1,1,1,1,1,1,1,1,1] = (-2828 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-931),([8,2,1,1,1,1,1,1],966),([8,3,3,1,1],-931)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65508,node65152x65508,node58496x65508,by simp⟩

theorem node337024x524068 : directEndpoint [8,3,3,3,2] [3,3,3,1,1,1,1,1,1,1,1,1,1] = (1302 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],413),([8,2,2,2,2],-42),([8,3,3,1,1],-931)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65508,node43648x65508,node58496x65508,by simp⟩

theorem node4007040x4192548 : directEndpoint [8,3,3,3,2,1,1,1] [3,3,3,3,1,1,1,1,1,1,1,1,1,1] = (7448 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],1869),([8,2,2,2,2,1,1,1],1449),([8,3,3,1,1,1,1,1],-2828),([8,3,3,3,2],1302)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x524068,node502400x524068,node517248x524068,node337024x524068,by simp⟩

theorem node61568x65508 : directEndpoint [8,5,1,1,1] [3,3,1,1,1,1,1,1,1,1,1,1] = (525 : ℤ) := by
  decide +kernel

theorem node520320x524068 : directEndpoint [8,5,1,1,1,1,1,1] [3,3,3,1,1,1,1,1,1,1,1,1,1] = (1449 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1,1],-42),([8,2,1,1,1,1,1,1],966),([8,5,1,1,1],525)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65040x65508,node65152x65508,node61568x65508,by simp⟩

theorem node53376x65508 : directEndpoint [8,5,2,1] [3,3,1,1,1,1,1,1,1,1,1,1] = (128 : ℤ) := by
  decide +kernel

theorem node348288x524068 : directEndpoint [8,5,2,2,2] [3,3,3,1,1,1,1,1,1,1,1,1,1] = (855 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],500),([8,2,2,2,2],-42),([8,5,1,1,1],525),([8,5,2,1],128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x65508,node43648x65508,node61568x65508,node53376x65508,by simp⟩

theorem node4018304x4192548 : directEndpoint [8,5,2,2,2,1,1,1] [3,3,3,3,1,1,1,1,1,1,1,1,1,1] = (4608 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,1,1,1],855),([8,2,2,2,2,1,1,1],1449),([8,5,1,1,1,1,1,1],1449),([8,5,2,2,2],855)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node502288x524068,node502400x524068,node520320x524068,node348288x524068,by simp⟩

theorem node462976x524068 : directEndpoint [8,5,4,1,1] [3,3,3,1,1,1,1,1,1,1,1,1,1] = (1869 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],413),([8,3,3,1,1],-931),([8,5,1,1,1],525)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65508,node58496x65508,node61568x65508,by simp⟩

theorem node4132992x4192548 : directEndpoint [8,5,4,1,1,1,1,1] [3,3,3,3,1,1,1,1,1,1,1,1,1,1] = (7448 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],1302),([8,3,3,1,1,1,1,1],-2828),([8,5,1,1,1,1,1,1],1449),([8,5,4,1,1],1869)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x524068,node517248x524068,node520320x524068,node462976x524068,by simp⟩

theorem node2691200x4192548 : directEndpoint [8,5,4,3,2] [3,3,3,3,1,1,1,1,1,1,1,1,1,1] = (-5352 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-1326),([8,3,3,3,2],1302),([8,5,2,2,2],855),([8,5,4,1,1],1869)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x524068,node337024x524068,node348288x524068,node462976x524068,by simp⟩

theorem node32051328x33540388 : directEndpoint [8,5,4,3,2,1,1,1] [3,3,3,3,3,1,1,1,1,1,1,1,1,1,1] = (-30208 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,1,1,1],-5352),([8,3,3,3,2,1,1,1],7448),([8,5,2,2,2,1,1,1],4608),([8,5,4,1,1,1,1,1],7448),([8,5,4,3,2],-5352)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4006416x4192548,node4007040x4192548,node4018304x4192548,node4132992x4192548,node2691200x4192548,by simp⟩

theorem pass33540388 : sourceCheck [3,3,3,3,3,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node32051328x33540388]
  decide +kernel

#print axioms pass33540388
end
end KiwiLean.S0047.FiniteAtlas25
