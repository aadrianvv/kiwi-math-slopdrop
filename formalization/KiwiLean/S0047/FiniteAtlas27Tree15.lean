import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree14

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node479816x524244 : directEndpoint [4,3,3,3,2,2,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4806 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1,1],4806)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60072x65530,by simp⟩

theorem node16164x16382 : directEndpoint [3,3,3,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1925 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16208x16382 : directEndpoint [5,2,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-3135 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15504x16382 : directEndpoint [5,3,3,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2640 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64656x65530 : directEndpoint [5,3,3,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],-1925),([5,2,2,1,1,1,1,1],-3135),([5,3,1,1,1,1,1,1],-2618),([5,3,3,1,1,1],-2640)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16382,node16208x16382,node16272x16382,node15504x16382,by simp⟩

theorem node57872x65530 : directEndpoint [5,5,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node516624x524244 : directEndpoint [5,5,4,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1176 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],1232),([5,5,1,1,1,1,1,1],-1176),([5,5,4,1,1],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65530,node65040x65530,node57872x65530,by simp⟩

theorem node42128x65530 : directEndpoint [5,3,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node336400x524244 : directEndpoint [5,5,4,3,2] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1914 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],1232),([5,5,2,2,2],-550),([5,5,4,1,1],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65530,node43536x65530,node57872x65530,by simp⟩

theorem node7676432x8387912 : directEndpoint [5,5,4,3,2,2,1,1] [4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1716 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],4806),([5,5,4,1,1,1,1,1],-1176),([5,5,4,3,2],-1914)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524244,node516624x524244,node336400x524244,by simp⟩

theorem node58496x65530 : directEndpoint [8,3,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node517248x524244 : directEndpoint [8,3,3,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4774 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],1232),([8,2,1,1,1,1,1,1],-2310),([8,3,3,1,1],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65530,node65152x65530,node58496x65530,by simp⟩

theorem node337024x524244 : directEndpoint [8,3,3,3,2] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1176 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],1232),([8,2,2,2,2],-1176),([8,3,3,1,1],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65530,node43648x65530,node58496x65530,by simp⟩

theorem node7677056x8387912 : directEndpoint [8,3,3,3,2,2,1,1] [4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (8404 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],4806),([8,3,3,1,1,1,1,1],4774),([8,3,3,3,2],-1176)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x524244,node517248x524244,node337024x524244,by simp⟩

theorem node401536x524244 : directEndpoint [8,6,4,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4806 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8387912 : directEndpoint [8,6,4,1,1,1,1,1] [4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-8404 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],-1176),([8,3,3,1,1,1,1,1],4774),([8,6,4,1],4806)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x524244,node517248x524244,node401536x524244,by simp⟩

theorem node5382272x8387912 : directEndpoint [8,6,4,3,2] [4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1716 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-1914),([8,3,3,3,2],-1176),([8,6,4,1],4806)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x524244,node337024x524244,node401536x524244,by simp⟩

theorem node122822784x134206600 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-20240 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],1716),([8,3,3,3,2,2,1,1],8404),([8,6,4,1,1,1,1,1],-8404),([8,6,4,3,2],-1716)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8387912,node7677056x8387912,node8265856x8387912,node5382272x8387912,by simp⟩

theorem pass134206600 : sourceCheck [4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134206600]
  decide +kernel

theorem node479816x523604 : directEndpoint [4,3,3,3,2,2,1,1] [3,2,2,2,2,1,1,1,1,1,1,1,1] = (-18 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1,1],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60072x65450,by simp⟩

theorem node3876x4090 : directEndpoint [3,3,3,1,1,1] [2,2,1,1,1,1,1,1,1,1] = (50 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x16362 : directEndpoint [3,3,3,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-105 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],111),([3,3,1,1,1,1,1,1],56),([3,3,3,1,1,1],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x4090,node4068x4090,node3876x4090,by simp⟩

theorem node3216x4090 : directEndpoint [5,3,3,1] [2,2,1,1,1,1,1,1,1,1] = (14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15504x16362 : directEndpoint [5,3,3,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1],50),([5,2,2,1,1,1],-112),([5,3,1,1,1,1],-132),([5,3,3,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3876x4090,node3920x4090,node3984x4090,node3216x4090,by simp⟩

theorem node64656x65450 : directEndpoint [5,3,3,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],-105),([5,2,2,1,1,1,1,1],229),([5,3,1,1,1,1,1,1],182),([5,3,3,1,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16362,node16208x16362,node16272x16362,node15504x16362,by simp⟩

theorem node14472x16362 : directEndpoint [4,4,4,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-49 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8720x16362 : directEndpoint [5,5,4] [2,2,2,1,1,1,1,1,1,1,1] = (42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node57872x65450 : directEndpoint [5,5,4,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],-49),([5,5,2,1,1],-175),([5,5,4],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x16362,node14864x16362,node8720x16362,by simp⟩

theorem node516624x523604 : directEndpoint [5,5,4,1,1,1,1,1] [3,2,2,2,2,1,1,1,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-168),([5,5,1,1,1,1,1,1],280),([5,5,4,1,1],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65450,node65040x65450,node57872x65450,by simp⟩

theorem node10532x16362 : directEndpoint [3,3,3,3,2] [2,2,2,1,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node9360x16362 : directEndpoint [5,3,3,3] [2,2,2,1,1,1,1,1,1,1,1] = (49 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node42128x65450 : directEndpoint [5,3,3,3,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],-42),([5,3,2,2,2],175),([5,3,3,3],49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16362,node10896x16362,node9360x16362,by simp⟩

theorem node336400x523604 : directEndpoint [5,5,4,3,2] [3,2,2,2,2,1,1,1,1,1,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-168),([5,5,2,2,2],330),([5,5,4,1,1],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65450,node43536x65450,node57872x65450,by simp⟩

theorem node7676432x8377672 : directEndpoint [5,5,4,3,2,2,1,1] [4,3,2,2,2,2,1,1,1,1,1,1,1,1] = (268 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-18),([5,5,4,1,1,1,1,1],280),([5,5,4,3,2],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x523604,node516624x523604,node336400x523604,by simp⟩

theorem node14624x16362 : directEndpoint [6,3,3,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node9344x16362 : directEndpoint [8,3,3] [2,2,2,1,1,1,1,1,1,1,1] = (105 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58496x65450 : directEndpoint [8,3,3,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1],-16),([8,2,2,1,1],-182),([8,3,1,1,1],-229),([8,3,3],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14624x16362,node14976x16362,node15488x16362,node9344x16362,by simp⟩

theorem node517248x523604 : directEndpoint [8,3,3,1,1,1,1,1] [3,2,2,2,2,1,1,1,1,1,1,1,1] = (-714 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-168),([8,2,1,1,1,1,1,1],378),([8,3,3,1,1],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65450,node65152x65450,node58496x65450,by simp⟩

theorem node337024x523604 : directEndpoint [8,3,3,3,2] [3,2,2,2,2,1,1,1,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-168),([8,2,2,2,2],280),([8,3,3,1,1],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65450,node43648x65450,node58496x65450,by simp⟩

theorem node7677056x8377672 : directEndpoint [8,3,3,3,2,2,1,1] [4,3,2,2,2,2,1,1,1,1,1,1,1,1] = (-452 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-18),([8,3,3,1,1,1,1,1],-714),([8,3,3,3,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x523604,node517248x523604,node337024x523604,by simp⟩

theorem node401536x523604 : directEndpoint [8,6,4,1] [3,2,2,2,2,1,1,1,1,1,1,1,1] = (-18 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8377672 : directEndpoint [8,6,4,1,1,1,1,1] [4,3,2,2,2,2,1,1,1,1,1,1,1,1] = (452 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],280),([8,3,3,1,1,1,1,1],-714),([8,6,4,1],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x523604,node517248x523604,node401536x523604,by simp⟩

theorem node5382272x8377672 : directEndpoint [8,6,4,3,2] [4,3,2,2,2,2,1,1,1,1,1,1,1,1] = (-268 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],6),([8,3,3,3,2],280),([8,6,4,1],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x523604,node337024x523604,node401536x523604,by simp⟩

theorem node122822784x134042760 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,3,2,2,2,2,1,1,1,1,1,1,1,1] = (368 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],268),([8,3,3,3,2,2,1,1],-452),([8,6,4,1,1,1,1,1],452),([8,6,4,3,2],-268)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8377672,node7677056x8377672,node8265856x8377672,node5382272x8377672,by simp⟩

theorem pass134042760 : sourceCheck [4,4,3,2,2,2,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134042760]
  decide +kernel

theorem node479816x513364 : directEndpoint [4,3,3,3,2,2,1,1] [3,2,2,2,2,2,2,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60072x64170,by simp⟩

theorem node3876x4010 : directEndpoint [3,3,3,1,1,1] [2,2,2,2,1,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x16042 : directEndpoint [3,3,3,1,1,1,1,1] [2,2,2,2,2,1,1,1,1] = (3 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],3),([3,3,1,1,1,1,1,1],8),([3,3,3,1,1,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x4010,node4068x4010,node3876x4010,by simp⟩

theorem node3216x4010 : directEndpoint [5,3,3,1] [2,2,2,2,1,1,1,1] = (-18 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15504x16042 : directEndpoint [5,3,3,1,1,1] [2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1],2),([5,2,2,1,1,1],-16),([5,3,1,1,1,1],12),([5,3,3,1],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3876x4010,node3920x4010,node3984x4010,node3216x4010,by simp⟩

theorem node64656x64170 : directEndpoint [5,3,3,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (-80 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],3),([5,2,2,1,1,1,1,1],25),([5,3,1,1,1,1,1,1],-10),([5,3,3,1,1,1],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16042,node16208x16042,node16272x16042,node15504x16042,by simp⟩

theorem node14472x16042 : directEndpoint [4,4,4,1,1] [2,2,2,2,2,1,1,1,1] = (35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8720x16042 : directEndpoint [5,5,4] [2,2,2,2,2,1,1,1,1] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node57872x64170 : directEndpoint [5,5,4,1,1] [2,2,2,2,2,2,1,1,1,1] = (-80 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],35),([5,5,2,1,1],-35),([5,5,4],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x16042,node14864x16042,node8720x16042,by simp⟩

theorem node516624x513364 : directEndpoint [5,5,4,1,1,1,1,1] [3,2,2,2,2,2,2,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-80),([5,5,1,1,1,1,1,1],40),([5,5,4,1,1],-80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x64170,node65040x64170,node57872x64170,by simp⟩

theorem node10532x16042 : directEndpoint [3,3,3,3,2] [2,2,2,2,2,1,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node9360x16042 : directEndpoint [5,3,3,3] [2,2,2,2,2,1,1,1,1] = (-35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node42128x64170 : directEndpoint [5,3,3,3,2] [2,2,2,2,2,2,1,1,1,1] = (-80 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],-10),([5,3,2,2,2],35),([5,3,3,3],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16042,node10896x16042,node9360x16042,by simp⟩

theorem node336400x513364 : directEndpoint [5,5,4,3,2] [3,2,2,2,2,2,2,1,1,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-80),([5,5,2,2,2],90),([5,5,4,1,1],-80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x64170,node43536x64170,node57872x64170,by simp⟩

theorem node7676432x8213832 : directEndpoint [5,5,4,3,2,2,1,1] [4,3,2,2,2,2,2,2,1,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-90),([5,5,4,1,1,1,1,1],40),([5,5,4,3,2],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x513364,node516624x513364,node336400x513364,by simp⟩

theorem node14624x16042 : directEndpoint [6,3,3,1,1] [2,2,2,2,2,1,1,1,1] = (-48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node9344x16042 : directEndpoint [8,3,3] [2,2,2,2,2,1,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58496x64170 : directEndpoint [8,3,3,1,1] [2,2,2,2,2,2,1,1,1,1] = (-80 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1],-48),([8,2,2,1,1],10),([8,3,1,1,1],-25),([8,3,3],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14624x16042,node14976x16042,node15488x16042,node9344x16042,by simp⟩

theorem node517248x513364 : directEndpoint [8,3,3,1,1,1,1,1] [3,2,2,2,2,2,2,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-80),([8,2,1,1,1,1,1,1],-70),([8,3,3,1,1],-80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x64170,node65152x64170,node58496x64170,by simp⟩

theorem node337024x513364 : directEndpoint [8,3,3,3,2] [3,2,2,2,2,2,2,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-80),([8,2,2,2,2],40),([8,3,3,1,1],-80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x64170,node43648x64170,node58496x64170,by simp⟩

theorem node7677056x8213832 : directEndpoint [8,3,3,3,2,2,1,1] [4,3,2,2,2,2,2,2,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-90),([8,3,3,1,1,1,1,1],-90),([8,3,3,3,2],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x513364,node517248x513364,node337024x513364,by simp⟩

theorem node401536x513364 : directEndpoint [8,6,4,1] [3,2,2,2,2,2,2,1,1,1,1] = (-90 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8213832 : directEndpoint [8,6,4,1,1,1,1,1] [4,3,2,2,2,2,2,2,1,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],40),([8,3,3,1,1,1,1,1],-90),([8,6,4,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x513364,node517248x513364,node401536x513364,by simp⟩

theorem node5382272x8213832 : directEndpoint [8,6,4,3,2] [4,3,2,2,2,2,2,2,1,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],70),([8,3,3,3,2],40),([8,6,4,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x513364,node337024x513364,node401536x513364,by simp⟩

theorem node122822784x131421320 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,3,2,2,2,2,2,2,1,1,1,1] = (240 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],20),([8,3,3,3,2,2,1,1],-140),([8,6,4,1,1,1,1,1],140),([8,6,4,3,2],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8213832,node7677056x8213832,node8265856x8213832,node5382272x8213832,by simp⟩

theorem pass131421320 : sourceCheck [4,4,3,2,2,2,2,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131421320]
  decide +kernel

theorem node479816x349524 : directEndpoint [4,3,3,3,2,2,1,1] [3,2,2,2,2,2,2,2,2] = (-210 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1,1],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60072x43690,by simp⟩

theorem node3876x2730 : directEndpoint [3,3,3,1,1,1] [2,2,2,2,2,2] = (-30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x10922 : directEndpoint [3,3,3,1,1,1,1,1] [2,2,2,2,2,2,2] = (63 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],-9),([3,3,1,1,1,1,1,1],24),([3,3,3,1,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x2730,node4068x2730,node3876x2730,by simp⟩

theorem node3216x2730 : directEndpoint [5,3,3,1] [2,2,2,2,2,2] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15504x10922 : directEndpoint [5,3,3,1,1,1] [2,2,2,2,2,2,2] = (-112 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1],-30),([5,2,2,1,1,1],16),([5,3,1,1,1,1],-36),([5,3,3,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3876x2730,node3920x2730,node3984x2730,node3216x2730,by simp⟩

theorem node64656x43690 : directEndpoint [5,3,3,1,1,1,1,1] [2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],63),([5,2,2,1,1,1,1,1],-35),([5,3,1,1,1,1,1,1],70),([5,3,3,1,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x10922,node16208x10922,node16272x10922,node15504x10922,by simp⟩

theorem node14472x10922 : directEndpoint [4,4,4,1,1] [2,2,2,2,2,2,2] = (-105 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8720x10922 : directEndpoint [5,5,4] [2,2,2,2,2,2,2] = (-70 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node57872x43690 : directEndpoint [5,5,4,1,1] [2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],-105),([5,5,2,1,1],105),([5,5,4],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x10922,node14864x10922,node8720x10922,by simp⟩

theorem node516624x349524 : directEndpoint [5,5,4,1,1,1,1,1] [3,2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],280),([5,5,1,1,1,1,1,1],280),([5,5,4,1,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x43690,node65040x43690,node57872x43690,by simp⟩

theorem node10532x10922 : directEndpoint [3,3,3,3,2] [2,2,2,2,2,2,2] = (70 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node9360x10922 : directEndpoint [5,3,3,3] [2,2,2,2,2,2,2] = (105 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node42128x43690 : directEndpoint [5,3,3,3,2] [2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],70),([5,3,2,2,2],-105),([5,3,3,3],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x10922,node10896x10922,node9360x10922,by simp⟩

theorem node336400x349524 : directEndpoint [5,5,4,3,2] [3,2,2,2,2,2,2,2,2] = (70 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],280),([5,5,2,2,2],-630),([5,5,4,1,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x43690,node43536x43690,node57872x43690,by simp⟩

theorem node7676432x5592392 : directEndpoint [5,5,4,3,2,2,1,1] [4,3,2,2,2,2,2,2,2,2] = (140 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-210),([5,5,4,1,1,1,1,1],280),([5,5,4,3,2],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x349524,node516624x349524,node336400x349524,by simp⟩

theorem node14624x10922 : directEndpoint [6,3,3,1,1] [2,2,2,2,2,2,2] = (112 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node9344x10922 : directEndpoint [8,3,3] [2,2,2,2,2,2,2] = (-63 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node58496x43690 : directEndpoint [8,3,3,1,1] [2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1],112),([8,2,2,1,1],-70),([8,3,1,1,1],35),([8,3,3],-63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14624x10922,node14976x10922,node15488x10922,node9344x10922,by simp⟩

theorem node517248x349524 : directEndpoint [8,3,3,1,1,1,1,1] [3,2,2,2,2,2,2,2,2] = (630 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],280),([8,2,1,1,1,1,1,1],-70),([8,3,3,1,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x43690,node65152x43690,node58496x43690,by simp⟩

theorem node337024x349524 : directEndpoint [8,3,3,3,2] [3,2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],280),([8,2,2,2,2],280),([8,3,3,1,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x43690,node43648x43690,node58496x43690,by simp⟩

theorem node7677056x5592392 : directEndpoint [8,3,3,3,2,2,1,1] [4,3,2,2,2,2,2,2,2,2] = (700 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],-210),([8,3,3,1,1,1,1,1],630),([8,3,3,3,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x349524,node517248x349524,node337024x349524,by simp⟩

theorem node401536x349524 : directEndpoint [8,6,4,1] [3,2,2,2,2,2,2,2,2] = (-210 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x5592392 : directEndpoint [8,6,4,1,1,1,1,1] [4,3,2,2,2,2,2,2,2,2] = (-700 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],280),([8,3,3,1,1,1,1,1],630),([8,6,4,1],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x349524,node517248x349524,node401536x349524,by simp⟩

theorem node5382272x5592392 : directEndpoint [8,6,4,3,2] [4,3,2,2,2,2,2,2,2,2] = (-140 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],70),([8,3,3,3,2],280),([8,6,4,1],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x349524,node337024x349524,node401536x349524,by simp⟩

theorem node122822784x89478280 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,3,2,2,2,2,2,2,2,2] = (-1680 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],140),([8,3,3,3,2,2,1,1],700),([8,6,4,1,1,1,1,1],-700),([8,6,4,3,2],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x5592392,node7677056x5592392,node8265856x5592392,node5382272x5592392,by simp⟩

theorem pass89478280 : sourceCheck [4,4,3,2,2,2,2,2,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89478280]
  decide +kernel

theorem node60072x65492 : directEndpoint [4,2,2,2,2,2,1,1] [3,2,2,1,1,1,1,1,1,1,1,1] = (216 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1,1],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8104x8186,by simp⟩

theorem node479816x523940 : directEndpoint [4,3,3,3,2,2,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (216 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1,1],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60072x65492,by simp⟩

theorem node8144x8186 : directEndpoint [5,2,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7312x8186 : directEndpoint [5,3,3,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64656x65492 : directEndpoint [5,3,3,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1] = (-91 : ℤ) := by
  refine certified_endpoint [([5,2,1,1,1,1,1,1],-21),([5,3,3,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8144x8186,node7312x8186,by simp⟩

theorem node7696x8186 : directEndpoint [5,5,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65040x65492 : directEndpoint [5,5,1,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],112),([5,2,1,1,1,1,1,1],-21),([5,5,1,1,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8186,node8144x8186,node7696x8186,by simp⟩

theorem node57872x65492 : directEndpoint [5,5,4,1,1] [3,2,2,1,1,1,1,1,1,1,1,1] = (77 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],-112),([5,5,1,1,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8186,node7696x8186,by simp⟩

theorem node516624x523940 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-91),([5,5,1,1,1,1,1,1],-168),([5,5,4,1,1],77)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65492,node65040x65492,node57872x65492,by simp⟩

theorem node5456x8186 : directEndpoint [5,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node42128x65492 : directEndpoint [5,3,3,3,2] [3,2,2,1,1,1,1,1,1,1,1,1] = (77 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],-35),([5,3,3,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8186,node7312x8186,by simp⟩

theorem node5448x8186 : directEndpoint [4,3,2,2,2] [2,2,1,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43536x65492 : directEndpoint [5,5,2,2,2] [3,2,2,1,1,1,1,1,1,1,1,1] = (-310 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2],120),([5,2,2,2,2],-35),([5,5,1,1,1],-35),([5,5,2,1],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5448x8186,node5456x8186,node7696x8186,node6672x8186,by simp⟩

theorem node336400x523940 : directEndpoint [5,5,4,3,2] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (156 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],77),([5,5,2,2,2],-310),([5,5,4,1,1],77)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65492,node43536x65492,node57872x65492,by simp⟩

theorem node7676432x8383048 : directEndpoint [5,5,4,3,2,2,1,1] [4,3,3,2,2,1,1,1,1,1,1,1,1,1] = (372 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],216),([5,5,4,1,1,1,1,1],0),([5,5,4,3,2],156)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x523940,node516624x523940,node336400x523940,by simp⟩

theorem node7808x8186 : directEndpoint [8,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65152x65492 : directEndpoint [8,2,1,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  refine certified_endpoint [([5,2,1,1,1,1,1,1],-21),([8,2,1,1,1],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8144x8186,node7808x8186,by simp⟩

theorem node58496x65492 : directEndpoint [8,3,3,1,1] [3,2,2,1,1,1,1,1,1,1,1,1] = (-91 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],-112),([8,2,1,1,1],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8186,node7808x8186,by simp⟩

theorem node517248x523940 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-91),([8,2,1,1,1,1,1,1],-42),([8,3,3,1,1],-91)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65492,node65152x65492,node58496x65492,by simp⟩

theorem node43648x65492 : directEndpoint [8,2,2,2,2] [3,2,2,1,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],-35),([8,2,1,1,1],-21),([8,2,2,1],112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8186,node7808x8186,node6784x8186,by simp⟩

theorem node337024x523940 : directEndpoint [8,3,3,3,2] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],77),([8,2,2,2,2],-168),([8,3,3,1,1],-91)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65492,node43648x65492,node58496x65492,by simp⟩

theorem node7677056x8383048 : directEndpoint [8,3,3,3,2,2,1,1] [4,3,3,2,2,1,1,1,1,1,1,1,1,1] = (76 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1,1],216),([8,3,3,1,1,1,1,1],-140),([8,3,3,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479816x523940,node517248x523940,node337024x523940,by simp⟩

theorem node401536x523940 : directEndpoint [8,6,4,1] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (216 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8383048 : directEndpoint [8,6,4,1,1,1,1,1] [4,3,3,2,2,1,1,1,1,1,1,1,1,1] = (-76 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],0),([8,3,3,1,1,1,1,1],-140),([8,6,4,1],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x523940,node517248x523940,node401536x523940,by simp⟩

theorem node5382272x8383048 : directEndpoint [8,6,4,3,2] [4,3,3,2,2,1,1,1,1,1,1,1,1,1] = (-372 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],156),([8,3,3,3,2],0),([8,6,4,1],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x523940,node337024x523940,node401536x523940,by simp⟩

theorem node122822784x134128776 : directEndpoint [8,6,4,3,2,2,1,1] [4,4,3,3,2,2,1,1,1,1,1,1,1,1,1] = (-896 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],372),([8,3,3,3,2,2,1,1],76),([8,6,4,1,1,1,1,1],-76),([8,6,4,3,2],-372)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8383048,node7677056x8383048,node8265856x8383048,node5382272x8383048,by simp⟩

theorem pass134128776 : sourceCheck [4,4,3,3,2,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134128776]
  decide +kernel

#print axioms pass134128776
end
end KiwiLean.S0047.FiniteAtlas27
