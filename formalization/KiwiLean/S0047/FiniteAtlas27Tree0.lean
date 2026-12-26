import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node1919112x2097150 : directEndpoint [4,4,4,3,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-26302536 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2040336x2097150 : directEndpoint [5,5,4,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-25194000 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1384976x2097150 : directEndpoint [5,5,4,3,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-15519504 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7676432x8388602 : directEndpoint [5,5,4,3,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (67016040 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2,1,1],-26302536),([5,5,4,3,1,1,1,1],-25194000),([5,5,4,3,2,2],-15519504)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919112x2097150,node2040336x2097150,node1384976x2097150,by simp⟩

theorem node1919264x2097150 : directEndpoint [6,3,3,3,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-35302608 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2040352x2097150 : directEndpoint [6,4,4,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-29930472 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1384992x2097150 : directEndpoint [6,4,4,3,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-16325712 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7676448x8388602 : directEndpoint [6,4,4,3,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (55256256 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,2,1,1],-26302536),([6,3,3,3,2,2,1,1],-35302608),([6,4,4,3,1,1,1,1],-29930472),([6,4,4,3,2,2],-16325712)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919112x2097150,node1919264x2097150,node2040352x2097150,node1384992x2097150,by simp⟩

theorem node2066464x2097150 : directEndpoint [6,6,4,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-2387616 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1869856x2097150 : directEndpoint [6,6,4,3,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (16325712 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8161312x8388602 : directEndpoint [6,6,4,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-23449800 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1,1,1,1],-25194000),([6,4,4,3,1,1,1,1],-29930472),([6,6,4,1,1,1,1,1],-2387616),([6,6,4,3,1,1],16325712)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2040336x2097150,node2040352x2097150,node2066464x2097150,node1869856x2097150,by simp⟩

theorem node1345568x2097150 : directEndpoint [6,6,4,3,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (15519504 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node5539872x8388602 : directEndpoint [6,6,4,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1612416 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2],-15519504),([6,4,4,3,2,2],-16325712),([6,6,4,3,1,1],16325712),([6,6,4,3,2],15519504)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1384976x2097150,node1384992x2097150,node1869856x2097150,node1345568x2097150,by simp⟩

theorem node30705696x33554410 : directEndpoint [6,6,4,3,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (13302432 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,2,1,1],67016040),([6,4,4,3,2,2,1,1],55256256),([6,6,4,3,1,1,1,1],-23449800),([6,6,4,3,2,2],-1612416)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676432x8388602,node7676448x8388602,node8161312x8388602,node5539872x8388602,by simp⟩

theorem node1922176x2097150 : directEndpoint [8,3,2,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-6651216 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2040960x2097150 : directEndpoint [8,3,3,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-2586584 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1385600x2097150 : directEndpoint [8,3,3,3,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (2387616 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7677056x8388602 : directEndpoint [8,3,3,3,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-28452424 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,2,2,1,1],-35302608),([8,3,2,2,2,2,1,1],-6651216),([8,3,3,3,1,1,1,1],-2586584),([8,3,3,3,2,2],2387616)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919264x2097150,node1922176x2097150,node2040960x2097150,node1385600x2097150,by simp⟩

theorem node2066560x2097150 : directEndpoint [8,4,4,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (2586584 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1869952x2097150 : directEndpoint [8,4,4,3,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (29930472 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8161408x8388602 : directEndpoint [8,4,4,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-54687776 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,1,1,1,1],-29930472),([8,3,3,3,1,1,1,1],-2586584),([8,4,4,1,1,1,1,1],2586584),([8,4,4,3,1,1],29930472)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2040352x2097150,node2040960x2097150,node2066560x2097150,node1869952x2097150,by simp⟩

theorem node1345664x2097150 : directEndpoint [8,4,4,3,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (25194000 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node5539968x8388602 : directEndpoint [8,4,4,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-23449800 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,2,2],-16325712),([8,3,3,3,2,2],2387616),([8,4,4,3,1,1],29930472),([8,4,4,3,2],25194000)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1384992x2097150,node1385600x2097150,node1869952x2097150,node1345664x2097150,by simp⟩

theorem node30705792x33554410 : directEndpoint [8,4,4,3,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (161846256 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,2,2,1,1],55256256),([8,3,3,3,2,2,1,1],-28452424),([8,4,4,3,1,1,1,1],-54687776),([8,4,4,3,2,2],-23449800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7676448x8388602,node7677056x8388602,node8161408x8388602,node5539968x8388602,by simp⟩

theorem node2072704x2097150 : directEndpoint [8,6,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (6651216 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1974400x2097150 : directEndpoint [8,6,4,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (35302608 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8265856x8388602 : directEndpoint [8,6,4,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-28452424 : ℤ) := by
  refine certified_endpoint [([6,6,4,1,1,1,1,1],-2387616),([8,4,4,1,1,1,1,1],2586584),([8,6,2,1,1,1,1,1],6651216),([8,6,4,1,1,1],35302608)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2066464x2097150,node2066560x2097150,node2072704x2097150,node1974400x2097150,by simp⟩

theorem node1187968x2097150 : directEndpoint [8,6,4,3] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (26302536 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7479424x8388602 : directEndpoint [8,6,4,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (55256256 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,1,1],16325712),([8,4,4,3,1,1],29930472),([8,6,4,1,1,1],35302608),([8,6,4,3],26302536)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1869856x2097150,node1869952x2097150,node1974400x2097150,node1187968x2097150,by simp⟩

theorem node32645248x33554410 : directEndpoint [8,6,4,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-161846256 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,1,1,1,1],-23449800),([8,4,4,3,1,1,1,1],-54687776),([8,6,4,1,1,1,1,1],-28452424),([8,6,4,3,1,1],55256256)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8161312x8388602,node8161408x8388602,node8265856x8388602,node7479424x8388602,by simp⟩

theorem node5382272x8388602 : directEndpoint [8,6,4,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (67016040 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node22159488x33554410 : directEndpoint [8,6,4,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-13302432 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2,2],-1612416),([8,4,4,3,2,2],-23449800),([8,6,4,3,1,1],55256256),([8,6,4,3,2],67016040)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5539872x8388602,node5539968x8388602,node7479424x8388602,node5382272x8388602,by simp⟩

theorem node122822784x134217642 : directEndpoint [8,6,4,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (350297376 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,2,2,1,1],13302432),([8,4,4,3,2,2,1,1],161846256),([8,6,4,3,1,1,1,1],-161846256),([8,6,4,3,2,2],-13302432)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30705696x33554410,node30705792x33554410,node32645248x33554410,node22159488x33554410,by simp⟩

theorem pass134217642 : sourceCheck [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134217642]
  decide +kernel

#print axioms pass134217642
end
end KiwiLean.S0047.FiniteAtlas27
