import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree15

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node60072x64852 : directEndpoint [4,2,2,2,2,2,1,1] [3,2,2,2,2,1,1,1,1,1] = (-36 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1,1],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8104x8106,by simp⟩

theorem node479816x518820 : directEndpoint [4,3,3,3,2,2,1,1] [3,3,2,2,2,2,1,1,1,1,1] = (-36 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1,1],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60072x64852,by simp⟩

theorem node8144x8106 : directEndpoint [5,2,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (-21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7312x8106 : directEndpoint [5,3,3,1,1] [2,2,2,2,1,1,1,1,1] = (-48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64656x64852 : directEndpoint [5,3,3,1,1,1,1,1] [3,2,2,2,2,1,1,1,1,1] = (-27 : ℤ) := by
  refine certified_endpoint [([5,2,1,1,1,1,1,1],-21),([5,3,3,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8144x8106,node7312x8106,by simp⟩

theorem node7696x8106 : directEndpoint [5,5,1,1,1] [2,2,2,2,1,1,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65040x64852 : directEndpoint [5,5,1,1,1,1,1,1] [3,2,2,2,2,1,1,1,1,1] = (-32 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],8),([5,2,1,1,1,1,1,1],-21),([5,5,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8106,node8144x8106,node7696x8106,by simp⟩

theorem node57872x64852 : directEndpoint [5,5,4,1,1] [3,2,2,2,2,1,1,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],-48),([5,5,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8106,node7696x8106,by simp⟩

theorem node516624x518820 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,2,2,2,2,1,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-27),([5,5,1,1,1,1,1,1],-32),([5,5,4,1,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x64852,node65040x64852,node57872x64852,by simp⟩

theorem node5456x8106 : directEndpoint [5,2,2,2,2] [2,2,2,2,1,1,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node42128x64852 : directEndpoint [5,3,3,3,2] [3,2,2,2,2,1,1,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],-3),([5,3,3,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8106,node7312x8106,by simp⟩

theorem node5448x8106 : directEndpoint [4,3,2,2,2] [2,2,2,2,1,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43536x64852 : directEndpoint [5,5,2,2,2] [3,2,2,2,2,1,1,1,1,1] = (-30 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2],12),([5,2,2,2,2],-3),([5,5,1,1,1],-3),([5,5,2,1],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5448x8106,node5456x8106,node7696x8106,node6672x8106,by simp⟩

theorem node336400x518820 : directEndpoint [5,5,4,3,2] [3,3,2,2,2,2,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],45),([5,5,2,2,2],-30),([5,5,4,1,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x64852,node43536x64852,node57872x64852,by simp⟩

theorem node7676432x8301128 : directEndpoint [5,5,4,3,2,2,1,1] [4,3,3,2,2,2,2,1,1,1,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-36),([5,5,4,1,1,1,1,1],40),([5,5,4,3,2],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x518820,node516624x518820,node336400x518820,by simp⟩

theorem node7808x8106 : directEndpoint [8,2,1,1,1] [2,2,2,2,1,1,1,1,1] = (-21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65152x64852 : directEndpoint [8,2,1,1,1,1,1,1] [3,2,2,2,2,1,1,1,1,1] = (-42 : ℤ) := by
  refine certified_endpoint [([5,2,1,1,1,1,1,1],-21),([8,2,1,1,1],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8144x8106,node7808x8106,by simp⟩

theorem node58496x64852 : directEndpoint [8,3,3,1,1] [3,2,2,2,2,1,1,1,1,1] = (-27 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],-48),([8,2,1,1,1],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8106,node7808x8106,by simp⟩

theorem node517248x518820 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,2,2,2,2,1,1,1,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-27),([8,2,1,1,1,1,1,1],-42),([8,3,3,1,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x64852,node65152x64852,node58496x64852,by simp⟩

theorem node43648x64852 : directEndpoint [8,2,2,2,2] [3,2,2,2,2,1,1,1,1,1] = (-32 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],-3),([8,2,1,1,1],-21),([8,2,2,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8106,node7808x8106,node6784x8106,by simp⟩

theorem node337024x518820 : directEndpoint [8,3,3,3,2] [3,3,2,2,2,2,1,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],45),([8,2,2,2,2],-32),([8,3,3,1,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x64852,node43648x64852,node58496x64852,by simp⟩

theorem node7677056x8301128 : directEndpoint [8,3,3,3,2,2,1,1] [4,3,3,2,2,2,2,1,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-36),([8,3,3,1,1,1,1,1],-12),([8,3,3,3,2],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x518820,node517248x518820,node337024x518820,by simp⟩

theorem node401536x518820 : directEndpoint [8,6,4,1] [3,3,2,2,2,2,1,1,1,1,1] = (-36 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8301128 : directEndpoint [8,6,4,1,1,1,1,1] [4,3,3,2,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],40),([8,3,3,1,1,1,1,1],-12),([8,6,4,1],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x518820,node517248x518820,node401536x518820,by simp⟩

theorem node5382272x8301128 : directEndpoint [8,6,4,3,2] [4,3,3,2,2,2,2,1,1,1,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-60),([8,3,3,3,2],40),([8,6,4,1],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x518820,node337024x518820,node401536x518820,by simp⟩

theorem node122822784x132818056 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,3,3,2,2,2,2,1,1,1,1,1] = (128 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],-56),([8,3,3,3,2,2,1,1],-8),([8,6,4,1,1,1,1,1],8),([8,6,4,3,2],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8301128,node7677056x8301128,node8265856x8301128,node5382272x8301128,by simp⟩

theorem pass132818056 : sourceCheck [4,4,3,3,2,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132818056]
  decide +kernel

theorem node479816x524068 : directEndpoint [4,3,3,3,2,2,1,1] [3,3,3,1,1,1,1,1,1,1,1,1,1] = (567 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64656x65508 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1,1,1] = (-931 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8136x8188 : directEndpoint [4,3,1,1,1,1,1,1] [3,1,1,1,1,1,1,1,1,1,1] = (490 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8144x8188 : directEndpoint [5,2,1,1,1,1,1,1] [3,1,1,1,1,1,1,1,1,1,1] = (483 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7696x8188 : directEndpoint [5,5,1,1,1] [3,1,1,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65040x65508 : directEndpoint [5,5,1,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],490),([5,2,1,1,1,1,1,1],483),([5,5,1,1,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8188,node8144x8188,node7696x8188,by simp⟩

theorem node57872x65508 : directEndpoint [5,5,4,1,1] [3,3,1,1,1,1,1,1,1,1,1,1] = (413 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node516624x524068 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,3,1,1,1,1,1,1,1,1,1,1] = (1302 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-931),([5,5,1,1,1,1,1,1],-42),([5,5,4,1,1],413)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65508,node65040x65508,node57872x65508,by simp⟩

theorem node42128x65508 : directEndpoint [5,3,3,3,2] [3,3,1,1,1,1,1,1,1,1,1,1] = (413 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43536x65508 : directEndpoint [5,5,2,2,2] [3,3,1,1,1,1,1,1,1,1,1,1] = (500 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node336400x524068 : directEndpoint [5,5,4,3,2] [3,3,3,1,1,1,1,1,1,1,1,1,1] = (-1326 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],413),([5,5,2,2,2],500),([5,5,4,1,1],413)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65508,node43536x65508,node57872x65508,by simp⟩

theorem node7676432x8385096 : directEndpoint [5,5,4,3,2,2,1,1] [4,3,3,3,1,1,1,1,1,1,1,1,1,1] = (543 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],567),([5,5,4,1,1,1,1,1],1302),([5,5,4,3,2],-1326)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524068,node516624x524068,node336400x524068,by simp⟩

theorem node65152x65508 : directEndpoint [8,2,1,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1,1,1] = (966 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58496x65508 : directEndpoint [8,3,3,1,1] [3,3,1,1,1,1,1,1,1,1,1,1] = (-931 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node517248x524068 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,3,1,1,1,1,1,1,1,1,1,1] = (-2828 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-931),([8,2,1,1,1,1,1,1],966),([8,3,3,1,1],-931)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65508,node65152x65508,node58496x65508,by simp⟩

theorem node43648x65508 : directEndpoint [8,2,2,2,2] [3,3,1,1,1,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node337024x524068 : directEndpoint [8,3,3,3,2] [3,3,3,1,1,1,1,1,1,1,1,1,1] = (1302 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],413),([8,2,2,2,2],-42),([8,3,3,1,1],-931)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65508,node43648x65508,node58496x65508,by simp⟩

theorem node7677056x8385096 : directEndpoint [8,3,3,3,2,2,1,1] [4,3,3,3,1,1,1,1,1,1,1,1,1,1] = (-959 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],567),([8,3,3,1,1,1,1,1],-2828),([8,3,3,3,2],1302)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524068,node517248x524068,node337024x524068,by simp⟩

theorem node401536x524068 : directEndpoint [8,6,4,1] [3,3,3,1,1,1,1,1,1,1,1,1,1] = (567 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8385096 : directEndpoint [8,6,4,1,1,1,1,1] [4,3,3,3,1,1,1,1,1,1,1,1,1,1] = (959 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],1302),([8,3,3,1,1,1,1,1],-2828),([8,6,4,1],567)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x524068,node517248x524068,node401536x524068,by simp⟩

theorem node5382272x8385096 : directEndpoint [8,6,4,3,2] [4,3,3,3,1,1,1,1,1,1,1,1,1,1] = (-543 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-1326),([8,3,3,3,2],1302),([8,6,4,1],567)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x524068,node337024x524068,node401536x524068,by simp⟩

theorem node122822784x134161544 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,3,3,3,1,1,1,1,1,1,1,1,1,1] = (832 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],543),([8,3,3,3,2,2,1,1],-959),([8,6,4,1,1,1,1,1],959),([8,6,4,3,2],-543)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8385096,node7677056x8385096,node8265856x8385096,node5382272x8385096,by simp⟩

theorem pass134161544 : sourceCheck [4,4,3,3,3,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134161544]
  decide +kernel

theorem node479816x521508 : directEndpoint [4,3,3,3,2,2,1,1] [3,3,3,2,2,1,1,1,1,1,1] = (-9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64656x65188 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,2,2,1,1,1,1,1,1] = (53 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8136x8148 : directEndpoint [4,3,1,1,1,1,1,1] [3,2,2,1,1,1,1,1,1] = (-26 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8144x8148 : directEndpoint [5,2,1,1,1,1,1,1] [3,2,2,1,1,1,1,1,1] = (-21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7696x8148 : directEndpoint [5,5,1,1,1] [3,2,2,1,1,1,1,1,1] = (-11 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65040x65188 : directEndpoint [5,5,1,1,1,1,1,1] [3,3,2,2,1,1,1,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],-26),([5,2,1,1,1,1,1,1],-21),([5,5,1,1,1],-11)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8148,node8144x8148,node7696x8148,by simp⟩

theorem node57872x65188 : directEndpoint [5,5,4,1,1] [3,3,2,2,1,1,1,1,1,1] = (-43 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node516624x521508 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,3,2,2,1,1,1,1,1,1] = (-102 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],53),([5,5,1,1,1,1,1,1],-6),([5,5,4,1,1],-43)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65188,node65040x65188,node57872x65188,by simp⟩

theorem node42128x65188 : directEndpoint [5,3,3,3,2] [3,3,2,2,1,1,1,1,1,1] = (-43 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43536x65188 : directEndpoint [5,5,2,2,2] [3,3,2,2,1,1,1,1,1,1] = (20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node336400x521508 : directEndpoint [5,5,4,3,2] [3,3,3,2,2,1,1,1,1,1,1] = (66 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-43),([5,5,2,2,2],20),([5,5,4,1,1],-43)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65188,node43536x65188,node57872x65188,by simp⟩

theorem node7676432x8344136 : directEndpoint [5,5,4,3,2,2,1,1] [4,3,3,3,2,2,1,1,1,1,1,1] = (-45 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-9),([5,5,4,1,1,1,1,1],-102),([5,5,4,3,2],66)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x521508,node516624x521508,node336400x521508,by simp⟩

theorem node65152x65188 : directEndpoint [8,2,1,1,1,1,1,1] [3,3,2,2,1,1,1,1,1,1] = (-42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58496x65188 : directEndpoint [8,3,3,1,1] [3,3,2,2,1,1,1,1,1,1] = (53 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node517248x521508 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,3,2,2,1,1,1,1,1,1] = (148 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],53),([8,2,1,1,1,1,1,1],-42),([8,3,3,1,1],53)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65188,node65152x65188,node58496x65188,by simp⟩

theorem node43648x65188 : directEndpoint [8,2,2,2,2] [3,3,2,2,1,1,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node337024x521508 : directEndpoint [8,3,3,3,2] [3,3,3,2,2,1,1,1,1,1,1] = (-102 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-43),([8,2,2,2,2],-6),([8,3,3,1,1],53)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65188,node43648x65188,node58496x65188,by simp⟩

theorem node7677056x8344136 : directEndpoint [8,3,3,3,2,2,1,1] [4,3,3,3,2,2,1,1,1,1,1,1] = (37 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-9),([8,3,3,1,1,1,1,1],148),([8,3,3,3,2],-102)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x521508,node517248x521508,node337024x521508,by simp⟩

theorem node401536x521508 : directEndpoint [8,6,4,1] [3,3,3,2,2,1,1,1,1,1,1] = (-9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8344136 : directEndpoint [8,6,4,1,1,1,1,1] [4,3,3,3,2,2,1,1,1,1,1,1] = (-37 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],-102),([8,3,3,1,1,1,1,1],148),([8,6,4,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x521508,node517248x521508,node401536x521508,by simp⟩

theorem node5382272x8344136 : directEndpoint [8,6,4,3,2] [4,3,3,3,2,2,1,1,1,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],66),([8,3,3,3,2],-102),([8,6,4,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x521508,node337024x521508,node401536x521508,by simp⟩

theorem node122822784x133506184 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,3,3,3,2,2,1,1,1,1,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],-45),([8,3,3,3,2,2,1,1],37),([8,6,4,1,1,1,1,1],-37),([8,6,4,3,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8344136,node7677056x8344136,node8265856x8344136,node5382272x8344136,by simp⟩

theorem pass133506184 : sourceCheck [4,4,3,3,3,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133506184]
  decide +kernel

theorem node479816x480548 : directEndpoint [4,3,3,3,2,2,1,1] [3,3,3,2,2,2,2,1,1] = (-9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64656x60068 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,2,2,2,2,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8136x7508 : directEndpoint [4,3,1,1,1,1,1,1] [3,2,2,2,2,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8144x7508 : directEndpoint [5,2,1,1,1,1,1,1] [3,2,2,2,2,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7696x7508 : directEndpoint [5,5,1,1,1] [3,2,2,2,2,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65040x60068 : directEndpoint [5,5,1,1,1,1,1,1] [3,3,2,2,2,2,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],2),([5,2,1,1,1,1,1,1],3),([5,5,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x7508,node8144x7508,node7696x7508,by simp⟩

theorem node57872x60068 : directEndpoint [5,5,4,1,1] [3,3,2,2,2,2,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node516624x480548 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,3,2,2,2,2,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-3),([5,5,1,1,1,1,1,1],-2),([5,5,4,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x60068,node65040x60068,node57872x60068,by simp⟩

theorem node42128x60068 : directEndpoint [5,3,3,3,2] [3,3,2,2,2,2,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43536x60068 : directEndpoint [5,5,2,2,2] [3,3,2,2,2,2,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node336400x480548 : directEndpoint [5,5,4,3,2] [3,3,3,2,2,2,2,1,1] = (18 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-3),([5,5,2,2,2],-12),([5,5,4,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x60068,node43536x60068,node57872x60068,by simp⟩

theorem node7676432x7688776 : directEndpoint [5,5,4,3,2,2,1,1] [4,3,3,3,2,2,2,2,1,1] = (7 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-9),([5,5,4,1,1,1,1,1],-2),([5,5,4,3,2],18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x480548,node516624x480548,node336400x480548,by simp⟩

theorem node65152x60068 : directEndpoint [8,2,1,1,1,1,1,1] [3,3,2,2,2,2,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58496x60068 : directEndpoint [8,3,3,1,1] [3,3,2,2,2,2,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node517248x480548 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,3,2,2,2,2,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-3),([8,2,1,1,1,1,1,1],6),([8,3,3,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x60068,node65152x60068,node58496x60068,by simp⟩

theorem node43648x60068 : directEndpoint [8,2,2,2,2] [3,3,2,2,2,2,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node337024x480548 : directEndpoint [8,3,3,3,2] [3,3,3,2,2,2,2,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-3),([8,2,2,2,2],-2),([8,3,3,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x60068,node43648x60068,node58496x60068,by simp⟩

theorem node7677056x7688776 : directEndpoint [8,3,3,3,2,2,1,1] [4,3,3,3,2,2,2,2,1,1] = (-23 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-9),([8,3,3,1,1,1,1,1],-12),([8,3,3,3,2],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x480548,node517248x480548,node337024x480548,by simp⟩

theorem node401536x480548 : directEndpoint [8,6,4,1] [3,3,3,2,2,2,2,1,1] = (-9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x7688776 : directEndpoint [8,6,4,1,1,1,1,1] [4,3,3,3,2,2,2,2,1,1] = (23 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],-2),([8,3,3,1,1,1,1,1],-12),([8,6,4,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x480548,node517248x480548,node401536x480548,by simp⟩

theorem node5382272x7688776 : directEndpoint [8,6,4,3,2] [4,3,3,3,2,2,2,2,1,1] = (-7 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],18),([8,3,3,3,2],-2),([8,6,4,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x480548,node337024x480548,node401536x480548,by simp⟩

theorem node122822784x123020424 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,3,3,3,2,2,2,2,1,1] = (32 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],7),([8,3,3,3,2,2,1,1],-23),([8,6,4,1,1,1,1,1],23),([8,6,4,3,2],-7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x7688776,node7677056x7688776,node8265856x7688776,node5382272x7688776,by simp⟩

theorem pass123020424 : sourceCheck [4,4,3,3,3,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x123020424]
  decide +kernel

theorem node479816x522532 : directEndpoint [4,3,3,3,2,2,1,1] [3,3,3,3,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64656x65316 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,3,1,1,1,1,1,1,1] = (-70 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8136x8164 : directEndpoint [4,3,1,1,1,1,1,1] [3,3,1,1,1,1,1,1,1] = (-14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8144x8164 : directEndpoint [5,2,1,1,1,1,1,1] [3,3,1,1,1,1,1,1,1] = (42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7696x8164 : directEndpoint [5,5,1,1,1] [3,3,1,1,1,1,1,1,1] = (28 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65040x65316 : directEndpoint [5,5,1,1,1,1,1,1] [3,3,3,1,1,1,1,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],-14),([5,2,1,1,1,1,1,1],42),([5,5,1,1,1],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8164,node8144x8164,node7696x8164,by simp⟩

theorem node57872x65316 : directEndpoint [5,5,4,1,1] [3,3,3,1,1,1,1,1,1,1] = (56 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node516624x522532 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,3,3,1,1,1,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-70),([5,5,1,1,1,1,1,1],84),([5,5,4,1,1],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65316,node65040x65316,node57872x65316,by simp⟩

theorem node42128x65316 : directEndpoint [5,3,3,3,2] [3,3,3,1,1,1,1,1,1,1] = (56 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43536x65316 : directEndpoint [5,5,2,2,2] [3,3,3,1,1,1,1,1,1,1] = (-40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node336400x522532 : directEndpoint [5,5,4,3,2] [3,3,3,3,1,1,1,1,1,1,1] = (-72 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],56),([5,5,2,2,2],-40),([5,5,4,1,1],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65316,node43536x65316,node57872x65316,by simp⟩

theorem node7676432x8360520 : directEndpoint [5,5,4,3,2,2,1,1] [4,3,3,3,3,1,1,1,1,1,1,1] = (138 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],0),([5,5,4,1,1,1,1,1],210),([5,5,4,3,2],-72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x522532,node516624x522532,node336400x522532,by simp⟩

theorem node65152x65316 : directEndpoint [8,2,1,1,1,1,1,1] [3,3,3,1,1,1,1,1,1,1] = (84 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58496x65316 : directEndpoint [8,3,3,1,1] [3,3,3,1,1,1,1,1,1,1] = (-70 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node517248x522532 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,3,3,1,1,1,1,1,1,1] = (-224 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-70),([8,2,1,1,1,1,1,1],84),([8,3,3,1,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65316,node65152x65316,node58496x65316,by simp⟩

theorem node43648x65316 : directEndpoint [8,2,2,2,2] [3,3,3,1,1,1,1,1,1,1] = (84 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node337024x522532 : directEndpoint [8,3,3,3,2] [3,3,3,3,1,1,1,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],56),([8,2,2,2,2],84),([8,3,3,1,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65316,node43648x65316,node58496x65316,by simp⟩

theorem node7677056x8360520 : directEndpoint [8,3,3,3,2,2,1,1] [4,3,3,3,3,1,1,1,1,1,1,1] = (-14 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],0),([8,3,3,1,1,1,1,1],-224),([8,3,3,3,2],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x522532,node517248x522532,node337024x522532,by simp⟩

theorem node401536x522532 : directEndpoint [8,6,4,1] [3,3,3,3,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8360520 : directEndpoint [8,6,4,1,1,1,1,1] [4,3,3,3,3,1,1,1,1,1,1,1] = (14 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],210),([8,3,3,1,1,1,1,1],-224),([8,6,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x522532,node517248x522532,node401536x522532,by simp⟩

theorem node5382272x8360520 : directEndpoint [8,6,4,3,2] [4,3,3,3,3,1,1,1,1,1,1,1] = (-138 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-72),([8,3,3,3,2],210),([8,6,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x522532,node337024x522532,node401536x522532,by simp⟩

theorem node122822784x133768328 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,3,3,3,3,1,1,1,1,1,1,1] = (-248 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],138),([8,3,3,3,2,2,1,1],-14),([8,6,4,1,1,1,1,1],14),([8,6,4,3,2],-138)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8360520,node7677056x8360520,node8265856x8360520,node5382272x8360520,by simp⟩

theorem pass133768328 : sourceCheck [4,4,3,3,3,3,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133768328]
  decide +kernel

#print axioms pass133768328
end
end KiwiLean.S0047.FiniteAtlas27
