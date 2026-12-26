import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree8

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node8136x8186 : directEndpoint [4,3,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (112 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7496x8186 : directEndpoint [4,3,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (208 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32072x32746 : directEndpoint [4,3,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-320 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],112),([4,3,2,2,1,1],208)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8186,node7496x8186,by simp⟩

theorem node21832x32746 : directEndpoint [4,3,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (-88 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120136x130986 : directEndpoint [4,3,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (408 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1,1],-320),([4,3,2,2,2,2],-88)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32072x32746,node21832x32746,by simp⟩

theorem node8160x8186 : directEndpoint [6,1,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7968x8186 : directEndpoint [6,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-384 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32544x32746 : directEndpoint [6,3,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (448 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],112),([6,1,1,1,1,1,1,1],-48),([6,3,1,1,1,1],-384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8186,node8160x8186,node7968x8186,by simp⟩

theorem node5408x8186 : directEndpoint [6,3,2,2] [2,2,1,1,1,1,1,1,1,1,1] = (-56 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29984x32746 : directEndpoint [6,3,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (648 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1],208),([6,3,1,1,1,1],-384),([6,3,2,2],-56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7496x8186,node7968x8186,node5408x8186,by simp⟩

theorem node128288x130986 : directEndpoint [6,3,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-1416 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1,1],-320),([6,3,1,1,1,1,1,1],448),([6,3,2,2,1,1],648)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32072x32746,node32544x32746,node29984x32746,by simp⟩

theorem node21792x32746 : directEndpoint [6,3,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (448 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87328x130986 : directEndpoint [6,3,2,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-288 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2],-88),([6,3,2,2,1,1],648),([6,3,2,2,2],448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21832x32746,node29984x32746,node21792x32746,by simp⟩

theorem node480544x523946 : directEndpoint [6,3,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (2112 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],408),([6,3,2,2,1,1,1,1],-1416),([6,3,2,2,2,2],-288)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x130986,node128288x130986,node87328x130986,by simp⟩

theorem node8064x8186 : directEndpoint [8,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32640x32746 : directEndpoint [8,1,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,1,1,1,1,1,1,1],-48),([8,1,1,1,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8160x8186,node8064x8186,by simp⟩

theorem node7296x8186 : directEndpoint [8,3,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (216 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31872x32746 : directEndpoint [8,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-648 : ℤ) := by
  refine certified_endpoint [([6,3,1,1,1,1],-384),([8,1,1,1,1,1],-48),([8,3,1,1],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7968x8186,node8064x8186,node7296x8186,by simp⟩

theorem node130176x130986 : directEndpoint [8,3,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (1096 : ℤ) := by
  refine certified_endpoint [([6,3,1,1,1,1,1,1],448),([8,1,1,1,1,1,1,1],0),([8,3,1,1,1,1],-648)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32544x32746,node32640x32746,node31872x32746,by simp⟩

theorem node21632x32746 : directEndpoint [8,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node119936x130986 : directEndpoint [8,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (1296 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1,1],648),([8,3,1,1,1,1],-648),([8,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29984x32746,node31872x32746,node21632x32746,by simp⟩

theorem node513152x523946 : directEndpoint [8,3,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-3808 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1,1,1,1],-1416),([8,3,1,1,1,1,1,1],1096),([8,3,2,2,1,1],1296)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node128288x130986,node130176x130986,node119936x130986,by simp⟩

theorem node29824x32746 : directEndpoint [8,3,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-656 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x130986 : directEndpoint [8,3,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (1104 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2],448),([8,3,2,1,1],-656),([8,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21792x32746,node29824x32746,node21632x32746,by simp⟩

theorem node349312x523946 : directEndpoint [8,3,2,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-480 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2,2],-288),([8,3,2,2,1,1],1296),([8,3,2,2,2],1104)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87328x130986,node119936x130986,node87168x130986,by simp⟩

theorem node1922176x2095786 : directEndpoint [8,3,2,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (6400 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2,2,1,1],2112),([8,3,2,2,1,1,1,1],-3808),([8,3,2,2,2,2],-480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480544x523946,node513152x523946,node349312x523946,by simp⟩

theorem node8100x8186 : directEndpoint [3,3,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (272 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2026x2046 : directEndpoint [2,2,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1] = (-56 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2040x2046 : directEndpoint [4,1,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1] = (-48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1960x2046 : directEndpoint [4,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1] = (-224 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8104x8186 : directEndpoint [4,2,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (216 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],-56),([4,1,1,1,1,1,1,1],-48),([4,2,2,1,1,1],-224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x2046,node2040x2046,node1960x2046,by simp⟩

theorem node7816x8186 : directEndpoint [4,4,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-56 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32392x32746 : directEndpoint [4,4,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],272),([4,2,2,1,1,1,1,1],216),([4,4,2,1,1,1],-56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x8186,node8104x8186,node7816x8186,by simp⟩

theorem node7824x8186 : directEndpoint [5,3,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-384 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32400x32746 : directEndpoint [5,3,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (656 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],272),([5,3,2,1,1,1],-384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x8186,node7824x8186,by simp⟩

theorem node6672x8186 : directEndpoint [5,5,2,1] [2,2,1,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31248x32746 : directEndpoint [5,5,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-448 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1],-56),([5,3,2,1,1,1],-384),([5,5,2,1],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7816x8186,node7824x8186,node6672x8186,by simp⟩

theorem node129552x130986 : directEndpoint [5,5,2,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (1104 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1,1],0),([5,3,2,1,1,1,1,1],656),([5,5,2,1,1,1],-448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32392x32746,node32400x32746,node31248x32746,by simp⟩

theorem node7840x8186 : directEndpoint [6,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-384 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32416x32746 : directEndpoint [6,2,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (648 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1,1],216),([6,1,1,1,1,1,1,1],-48),([6,2,2,1,1,1],-384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8104x8186,node8160x8186,node7840x8186,by simp⟩

theorem node6688x8186 : directEndpoint [6,4,2,1] [2,2,1,1,1,1,1,1,1,1,1] = (208 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31264x32746 : directEndpoint [6,4,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-648 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1],-56),([6,2,2,1,1,1],-384),([6,4,2,1],208)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7816x8186,node7840x8186,node6688x8186,by simp⟩

theorem node129568x130986 : directEndpoint [6,4,2,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (1296 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1,1],0),([6,2,2,1,1,1,1,1],648),([6,4,2,1,1,1],-648)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32392x32746,node32416x32746,node31264x32746,by simp⟩

theorem node26656x32746 : directEndpoint [6,6,2,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (88 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node124960x130986 : directEndpoint [6,6,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-288 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1],-448),([6,4,2,1,1,1],-648),([6,6,2,1],88)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31248x32746,node31264x32746,node26656x32746,by simp⟩

theorem node518176x523946 : directEndpoint [6,6,2,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (480 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],1104),([6,4,2,1,1,1,1,1],1296),([6,6,2,1,1,1],-288)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x130986,node129568x130986,node124960x130986,by simp⟩

theorem node6784x8186 : directEndpoint [8,2,2,1] [2,2,1,1,1,1,1,1,1,1,1] = (112 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31360x32746 : directEndpoint [8,2,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-448 : ℤ) := by
  refine certified_endpoint [([6,2,2,1,1,1],-384),([8,1,1,1,1,1],-48),([8,2,2,1],112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7840x8186,node8064x8186,node6784x8186,by simp⟩

theorem node129664x130986 : directEndpoint [8,2,2,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (1096 : ℤ) := by
  refine certified_endpoint [([6,2,2,1,1,1,1,1],648),([8,1,1,1,1,1,1,1],0),([8,2,2,1,1,1],-448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32416x32746,node32640x32746,node31360x32746,by simp⟩

theorem node26752x32746 : directEndpoint [8,4,2,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (320 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node125056x130986 : directEndpoint [8,4,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-1416 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1,1],-648),([8,2,2,1,1,1],-448),([8,4,2,1],320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31264x32746,node31360x32746,node26752x32746,by simp⟩

theorem node518272x523946 : directEndpoint [8,4,2,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (3808 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1,1,1,1],1296),([8,2,2,1,1,1,1,1],1096),([8,4,2,1,1,1],-1416)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129568x130986,node129664x130986,node125056x130986,by simp⟩

theorem node106624x130986 : directEndpoint [8,6,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (408 : ℤ) := by
  refine certified_endpoint [([6,6,2,1],88),([8,4,2,1],320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node26656x32746,node26752x32746,by simp⟩

theorem node499840x523946 : directEndpoint [8,6,2,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-2112 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1,1],-288),([8,4,2,1,1,1],-1416),([8,6,2,1],408)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124960x130986,node125056x130986,node106624x130986,by simp⟩

theorem node2072704x2095786 : directEndpoint [8,6,2,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (6400 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1,1,1,1],480),([8,4,2,1,1,1,1,1],3808),([8,6,2,1,1,1],-2112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node518176x523946,node518272x523946,node499840x523946,by simp⟩

theorem node15376512x16766292 : directEndpoint [8,6,2,2,2,2,1,1] [3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (12800 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],6400),([8,6,2,1,1,1,1,1],6400)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2095786,node2072704x2095786,by simp⟩

theorem node122822784x134130340 : directEndpoint [8,6,4,3,2,2,1,1] [3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-12800 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2,2,1,1],12800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15376512x16766292,by simp⟩

theorem pass134130340 : sourceCheck [3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134130340]
  decide +kernel

theorem node8136x8106 : directEndpoint [4,3,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7496x8106 : directEndpoint [4,3,2,2,1,1] [2,2,2,2,1,1,1,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32072x32426 : directEndpoint [4,3,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],8),([4,3,2,2,1,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8106,node7496x8106,by simp⟩

theorem node21832x32426 : directEndpoint [4,3,2,2,2,2] [2,2,2,2,2,1,1,1,1,1] = (20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node120136x129706 : directEndpoint [4,3,2,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1,1],0),([4,3,2,2,2,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32072x32426,node21832x32426,by simp⟩

theorem node8160x8106 : directEndpoint [6,1,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7968x8106 : directEndpoint [6,3,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32544x32426 : directEndpoint [6,3,1,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],8),([6,1,1,1,1,1,1,1],8),([6,3,1,1,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8106,node8160x8106,node7968x8106,by simp⟩

theorem node5408x8106 : directEndpoint [6,3,2,2] [2,2,2,2,1,1,1,1,1] = (36 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29984x32426 : directEndpoint [6,3,2,2,1,1] [2,2,2,2,2,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1],-8),([6,3,1,1,1,1],16),([6,3,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7496x8106,node7968x8106,node5408x8106,by simp⟩

theorem node128288x129706 : directEndpoint [6,3,2,2,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1,1],0),([6,3,1,1,1,1,1,1],0),([6,3,2,2,1,1],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32072x32426,node32544x32426,node29984x32426,by simp⟩

theorem node21792x32426 : directEndpoint [6,3,2,2,2] [2,2,2,2,2,1,1,1,1,1] = (64 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87328x129706 : directEndpoint [6,3,2,2,2,2] [2,2,2,2,2,2,1,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2],20),([6,3,2,2,1,1],-60),([6,3,2,2,2],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21832x32426,node29984x32426,node21792x32426,by simp⟩

theorem node480544x518826 : directEndpoint [6,3,2,2,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-224 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-20),([6,3,2,2,1,1,1,1],60),([6,3,2,2,2,2],144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x129706,node128288x129706,node87328x129706,by simp⟩

theorem node8064x8106 : directEndpoint [8,1,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32640x32426 : directEndpoint [8,1,1,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,1,1,1,1,1,1,1],8),([8,1,1,1,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8160x8106,node8064x8106,by simp⟩

theorem node7296x8106 : directEndpoint [8,3,1,1] [2,2,2,2,1,1,1,1,1] = (-36 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31872x32426 : directEndpoint [8,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([6,3,1,1,1,1],16),([8,1,1,1,1,1],8),([8,3,1,1],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7968x8106,node8064x8106,node7296x8106,by simp⟩

theorem node130176x129706 : directEndpoint [8,3,1,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([6,3,1,1,1,1,1,1],0),([8,1,1,1,1,1,1,1],0),([8,3,1,1,1,1],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32544x32426,node32640x32426,node31872x32426,by simp⟩

theorem node21632x32426 : directEndpoint [8,3,2,2] [2,2,2,2,2,1,1,1,1,1] = (96 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node119936x129706 : directEndpoint [8,3,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-216 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1,1],-60),([8,3,1,1,1,1],60),([8,3,2,2],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29984x32426,node31872x32426,node21632x32426,by simp⟩

theorem node513152x518826 : directEndpoint [8,3,2,2,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (336 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1,1,1,1],60),([8,3,1,1,1,1,1,1],-60),([8,3,2,2,1,1],-216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node128288x129706,node130176x129706,node119936x129706,by simp⟩

theorem node29824x32426 : directEndpoint [8,3,2,1,1] [2,2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x129706 : directEndpoint [8,3,2,2,2] [2,2,2,2,2,2,1,1,1,1,1] = (200 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2],64),([8,3,2,1,1],-40),([8,3,2,2],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21792x32426,node29824x32426,node21632x32426,by simp⟩

theorem node349312x518826 : directEndpoint [8,3,2,2,2,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2,2],144),([8,3,2,2,1,1],-216),([8,3,2,2,2],200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87328x129706,node119936x129706,node87168x129706,by simp⟩

theorem node1922176x2075306 : directEndpoint [8,3,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-1120 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2,2,1,1],-224),([8,3,2,2,1,1,1,1],336),([8,3,2,2,2,2],560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480544x518826,node513152x518826,node349312x518826,by simp⟩

theorem node8100x8106 : directEndpoint [3,3,2,1,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2026x2026 : directEndpoint [2,2,2,1,1,1,1,1] [2,2,2,1,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2040x2026 : directEndpoint [4,1,1,1,1,1,1,1] [2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1960x2026 : directEndpoint [4,2,2,1,1,1] [2,2,2,1,1,1,1,1] = (16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8104x8106 : directEndpoint [4,2,2,1,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (-36 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],-12),([4,1,1,1,1,1,1,1],8),([4,2,2,1,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x2026,node2040x2026,node1960x2026,by simp⟩

theorem node7816x8106 : directEndpoint [4,4,2,1,1,1] [2,2,2,2,1,1,1,1,1] = (36 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32392x32426 : directEndpoint [4,4,2,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-96 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],24),([4,2,2,1,1,1,1,1],-36),([4,4,2,1,1,1],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x8106,node8104x8106,node7816x8106,by simp⟩

theorem node7824x8106 : directEndpoint [5,3,2,1,1,1] [2,2,2,2,1,1,1,1,1] = (-16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32400x32426 : directEndpoint [5,3,2,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],24),([5,3,2,1,1,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x8106,node7824x8106,by simp⟩

theorem node6672x8106 : directEndpoint [5,5,2,1] [2,2,2,2,1,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31248x32426 : directEndpoint [5,5,2,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-64 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1],36),([5,3,2,1,1,1],-16),([5,5,2,1],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7816x8106,node7824x8106,node6672x8106,by simp⟩

theorem node129552x129706 : directEndpoint [5,5,2,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (200 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1,1],-96),([5,3,2,1,1,1,1,1],40),([5,5,2,1,1,1],-64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32392x32426,node32400x32426,node31248x32426,by simp⟩

theorem node7840x8106 : directEndpoint [6,2,2,1,1,1] [2,2,2,2,1,1,1,1,1] = (16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32416x32426 : directEndpoint [6,2,2,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1,1],-36),([6,1,1,1,1,1,1,1],8),([6,2,2,1,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8104x8106,node8160x8106,node7840x8106,by simp⟩

theorem node6688x8106 : directEndpoint [6,4,2,1] [2,2,2,2,1,1,1,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31264x32426 : directEndpoint [6,4,2,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1],36),([6,2,2,1,1,1],16),([6,4,2,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7816x8106,node7840x8106,node6688x8106,by simp⟩

theorem node129568x129706 : directEndpoint [6,4,2,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-216 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1,1],-96),([6,2,2,1,1,1,1,1],-60),([6,4,2,1,1,1],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32392x32426,node32416x32426,node31264x32426,by simp⟩

theorem node26656x32426 : directEndpoint [6,6,2,1] [2,2,2,2,2,1,1,1,1,1] = (-20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node124960x129706 : directEndpoint [6,6,2,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1],-64),([6,4,2,1,1,1],60),([6,6,2,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31248x32426,node31264x32426,node26656x32426,by simp⟩

theorem node518176x518826 : directEndpoint [6,6,2,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],200),([6,4,2,1,1,1,1,1],-216),([6,6,2,1,1,1],144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x129706,node129568x129706,node124960x129706,by simp⟩

theorem node6784x8106 : directEndpoint [8,2,2,1] [2,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31360x32426 : directEndpoint [8,2,2,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,2,2,1,1,1],16),([8,1,1,1,1,1],8),([8,2,2,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7840x8106,node8064x8106,node6784x8106,by simp⟩

theorem node129664x129706 : directEndpoint [8,2,2,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([6,2,2,1,1,1,1,1],-60),([8,1,1,1,1,1,1,1],0),([8,2,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32416x32426,node32640x32426,node31360x32426,by simp⟩

theorem node26752x32426 : directEndpoint [8,4,2,1] [2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node125056x129706 : directEndpoint [8,4,2,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1,1],60),([8,2,2,1,1,1],0),([8,4,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31264x32426,node31360x32426,node26752x32426,by simp⟩

theorem node518272x518826 : directEndpoint [8,4,2,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-336 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1,1,1,1],-216),([8,2,2,1,1,1,1,1],-60),([8,4,2,1,1,1],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129568x129706,node129664x129706,node125056x129706,by simp⟩

theorem node106624x129706 : directEndpoint [8,6,2,1] [2,2,2,2,2,2,1,1,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([6,6,2,1],-20),([8,4,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node26656x32426,node26752x32426,by simp⟩

theorem node499840x518826 : directEndpoint [8,6,2,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (224 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1,1],144),([8,4,2,1,1,1],60),([8,6,2,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124960x129706,node125056x129706,node106624x129706,by simp⟩

theorem node2072704x2075306 : directEndpoint [8,6,2,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-1120 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1,1,1,1],-560),([8,4,2,1,1,1,1,1],-336),([8,6,2,1,1,1],224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node518176x518826,node518272x518826,node499840x518826,by simp⟩

theorem node15376512x16602452 : directEndpoint [8,6,2,2,2,2,1,1] [3,2,2,2,2,2,2,2,2,1,1,1,1,1] = (-2240 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-1120),([8,6,2,1,1,1,1,1],-1120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2075306,node2072704x2075306,by simp⟩

theorem node122822784x132819620 : directEndpoint [8,6,4,3,2,2,1,1] [3,3,2,2,2,2,2,2,2,2,1,1,1,1,1] = (2240 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2,2,1,1],-2240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15376512x16602452,by simp⟩

theorem pass132819620 : sourceCheck [3,3,2,2,2,2,2,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132819620]
  decide +kernel

theorem node15018x16378 : directEndpoint [2,2,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (173 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4010x4094 : directEndpoint [2,2,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-125 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4068x4094 : directEndpoint [3,3,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-224 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3748x4094 : directEndpoint [3,3,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-567 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16036x16378 : directEndpoint [3,3,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (916 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1,1],-125),([3,3,1,1,1,1,1,1],-224),([3,3,2,2,1,1],-567)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4010x4094,node4068x4094,node3748x4094,by simp⟩

theorem node10916x16378 : directEndpoint [3,3,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (375 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60068x65514 : directEndpoint [3,3,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1464 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],173),([3,3,2,2,1,1,1,1],916),([3,3,2,2,2,2],375)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16378,node16036x16378,node10916x16378,by simp⟩

theorem node4080x4094 : directEndpoint [5,1,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-90 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3984x4094 : directEndpoint [5,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-216 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16272x16378 : directEndpoint [5,3,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-98 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],-224),([5,1,1,1,1,1,1,1],-90),([5,3,1,1,1,1],-216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x4094,node4080x4094,node3984x4094,by simp⟩

theorem node14992x16378 : directEndpoint [5,3,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-486 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64144x65514 : directEndpoint [5,3,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (1500 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],916),([5,3,1,1,1,1,1,1],-98),([5,3,2,2,1,1],-486)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x16378,node16272x16378,node14992x16378,by simp⟩

theorem node10896x16378 : directEndpoint [5,3,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (-105 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43664x65514 : directEndpoint [5,3,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (756 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],375),([5,3,2,2,1,1],-486),([5,3,2,2,2],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x16378,node14992x16378,node10896x16378,by simp⟩

theorem node240272x262058 : directEndpoint [5,3,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-3720 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-1464),([5,3,2,2,1,1,1,1],1500),([5,3,2,2,2,2],756)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65514,node64144x65514,node43664x65514,by simp⟩

theorem node64800x65514 : directEndpoint [6,3,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (2304 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node62592x65514 : directEndpoint [8,3,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-2304 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node259200x262058 : directEndpoint [8,3,2,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (4608 : ℤ) := by
  refine certified_endpoint [([6,3,2,1,1,1,1,1],2304),([8,3,2,1,1,1],-2304)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64800x65514,node62592x65514,by simp⟩

theorem node1922176x2096468 : directEndpoint [8,3,2,2,2,2,1,1] [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (888 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],-3720),([8,3,2,1,1,1,1,1],4608)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x262058,node259200x262058,by simp⟩

theorem node14864x16378 : directEndpoint [5,5,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-105 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14880x16378 : directEndpoint [6,4,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-486 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10272x16378 : directEndpoint [6,6,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (375 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59424x65514 : directEndpoint [6,6,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-756 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1],-105),([6,4,2,1,1],-486),([6,6,2],375)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14864x16378,node14880x16378,node10272x16378,by simp⟩

theorem node14976x16378 : directEndpoint [8,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-98 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10368x16378 : directEndpoint [8,4,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (916 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59520x65514 : directEndpoint [8,4,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1500 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1],-486),([8,2,2,1,1],-98),([8,4,2],916)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14880x16378,node14976x16378,node10368x16378,by simp⟩

theorem node41088x65514 : directEndpoint [8,6,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (1464 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x262058 : directEndpoint [8,6,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-3720 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1],-756),([8,4,2,1,1],-1500),([8,6,2],1464)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59424x65514,node59520x65514,node41088x65514,by simp⟩

theorem node2072704x2096468 : directEndpoint [8,6,2,1,1,1,1,1] [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (888 : ℤ) := by
  refine certified_endpoint [([8,3,2,1,1,1,1,1],4608),([8,6,2,1,1],-3720)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node259200x262058,node237696x262058,by simp⟩

theorem node15376512x16771748 : directEndpoint [8,6,2,2,2,2,1,1] [3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1776 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],888),([8,6,2,1,1,1,1,1],888)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2096468,node2072704x2096468,by simp⟩

theorem node122822784x134173988 : directEndpoint [8,6,4,3,2,2,1,1] [3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1776 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2,2,1,1],1776)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15376512x16771748,by simp⟩

theorem pass134173988 : sourceCheck [3,3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134173988]
  decide +kernel

theorem node15018x16298 : directEndpoint [2,2,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1] = (33 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4010x4074 : directEndpoint [2,2,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1] = (-25 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4068x4074 : directEndpoint [3,3,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3748x4074 : directEndpoint [3,3,2,2,1,1] [2,2,2,1,1,1,1,1,1] = (-27 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16036x16298 : directEndpoint [3,3,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1,1],-25),([3,3,1,1,1,1,1,1],-8),([3,3,2,2,1,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4010x4074,node4068x4074,node3748x4074,by simp⟩

theorem node10916x16298 : directEndpoint [3,3,2,2,2,2] [2,2,2,2,1,1,1,1,1,1] = (27 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60068x65194 : directEndpoint [3,3,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],33),([3,3,2,2,1,1,1,1],60),([3,3,2,2,2,2],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16298,node16036x16298,node10916x16298,by simp⟩

theorem node4080x4074 : directEndpoint [5,1,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1] = (22 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3984x4074 : directEndpoint [5,3,1,1,1,1] [2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16272x16298 : directEndpoint [5,3,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (14 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],-8),([5,1,1,1,1,1,1,1],22),([5,3,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x4074,node4080x4074,node3984x4074,by simp⟩

theorem node14992x16298 : directEndpoint [5,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1] = (-54 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64144x65194 : directEndpoint [5,3,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (100 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],60),([5,3,1,1,1,1,1,1],14),([5,3,2,2,1,1],-54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x16298,node16272x16298,node14992x16298,by simp⟩

theorem node10896x16298 : directEndpoint [5,3,2,2,2] [2,2,2,2,1,1,1,1,1,1] = (19 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43664x65194 : directEndpoint [5,3,2,2,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (100 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],27),([5,3,2,2,1,1],-54),([5,3,2,2,2],19)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x16298,node14992x16298,node10896x16298,by simp⟩

theorem node240272x260778 : directEndpoint [5,3,2,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-320 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-120),([5,3,2,2,1,1,1,1],100),([5,3,2,2,2,2],100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65194,node64144x65194,node43664x65194,by simp⟩

theorem node64800x65194 : directEndpoint [6,3,2,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node62592x65194 : directEndpoint [8,3,2,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node259200x260778 : directEndpoint [8,3,2,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,3,2,1,1,1,1,1],0),([8,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64800x65194,node62592x65194,by simp⟩

theorem node1922176x2086228 : directEndpoint [8,3,2,2,2,2,1,1] [3,2,2,2,2,2,2,1,1,1,1,1,1] = (-320 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,2,1,1],-320),([8,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240272x260778,node259200x260778,by simp⟩

theorem node14864x16298 : directEndpoint [5,5,2,1,1] [2,2,2,2,1,1,1,1,1,1] = (19 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14880x16298 : directEndpoint [6,4,2,1,1] [2,2,2,2,1,1,1,1,1,1] = (-54 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10272x16298 : directEndpoint [6,6,2] [2,2,2,2,1,1,1,1,1,1] = (27 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59424x65194 : directEndpoint [6,6,2,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-100 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1],19),([6,4,2,1,1],-54),([6,6,2],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14864x16298,node14880x16298,node10272x16298,by simp⟩

theorem node14976x16298 : directEndpoint [8,2,2,1,1] [2,2,2,2,1,1,1,1,1,1] = (14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10368x16298 : directEndpoint [8,4,2] [2,2,2,2,1,1,1,1,1,1] = (60 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59520x65194 : directEndpoint [8,4,2,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-100 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1],-54),([8,2,2,1,1],14),([8,4,2],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14880x16298,node14976x16298,node10368x16298,by simp⟩

theorem node41088x65194 : directEndpoint [8,6,2] [2,2,2,2,2,1,1,1,1,1,1] = (120 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x260778 : directEndpoint [8,6,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-320 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1],-100),([8,4,2,1,1],-100),([8,6,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59424x65194,node59520x65194,node41088x65194,by simp⟩

theorem node2072704x2086228 : directEndpoint [8,6,2,1,1,1,1,1] [3,2,2,2,2,2,2,1,1,1,1,1,1] = (-320 : ℤ) := by
  refine certified_endpoint [([8,3,2,1,1,1,1,1],0),([8,6,2,1,1],-320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node259200x260778,node237696x260778,by simp⟩

theorem node15376512x16689828 : directEndpoint [8,6,2,2,2,2,1,1] [3,3,2,2,2,2,2,2,1,1,1,1,1,1] = (-640 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-320),([8,6,2,1,1,1,1,1],-320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2086228,node2072704x2086228,by simp⟩

theorem node122822784x133518628 : directEndpoint [8,6,4,3,2,2,1,1] [3,3,3,2,2,2,2,2,2,1,1,1,1,1,1] = (640 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2,2,1,1],-640)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15376512x16689828,by simp⟩

theorem pass133518628 : sourceCheck [3,3,3,2,2,2,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133518628]
  decide +kernel

#print axioms pass133518628
end
end KiwiLean.S0047.FiniteAtlas27
