import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree4

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node240264x262142 : directEndpoint [4,4,2,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-407160 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x262142 : directEndpoint [5,3,2,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-600600 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node256528x262142 : directEndpoint [5,5,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-390000 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node174608x262142 : directEndpoint [5,5,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-140140 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node961040x1048570 : directEndpoint [5,5,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (336700 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1,1],-407160),([5,3,2,2,2,2,1,1],-600600),([5,5,2,2,1,1,1,1],-390000),([5,5,2,2,2,2],-140140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240264x262142,node240272x262142,node256528x262142,node174608x262142,by simp⟩

theorem node240288x262142 : directEndpoint [6,2,2,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-191268 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node256544x262142 : directEndpoint [6,4,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-648648 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node174624x262142 : directEndpoint [6,4,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-206388 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node961056x1048570 : directEndpoint [6,4,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (256608 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1,1],-407160),([6,2,2,2,2,2,1,1],-191268),([6,4,2,2,1,1,1,1],-648648),([6,4,2,2,2,2],-206388)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240264x262142,node240288x262142,node256544x262142,node174624x262142,by simp⟩

theorem node260128x262142 : directEndpoint [6,6,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-12936 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239648x262142 : directEndpoint [6,6,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (206388 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1026080x1048570 : directEndpoint [6,6,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-452100 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,1,1,1,1],-390000),([6,4,2,2,1,1,1,1],-648648),([6,6,1,1,1,1,1,1],-12936),([6,6,2,2,1,1],206388)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node256528x262142,node256544x262142,node260128x262142,node239648x262142,by simp⟩

theorem node174112x262142 : directEndpoint [6,6,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (140140 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node698400x1048570 : directEndpoint [6,6,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-132496 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,2],-140140),([6,4,2,2,2,2],-206388),([6,6,2,2,1,1],206388),([6,6,2,2,2],140140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174608x262142,node174624x262142,node239648x262142,node174112x262142,by simp⟩

theorem node3844128x4194282 : directEndpoint [6,6,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (504504 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,2,1,1],336700),([6,4,2,2,2,2,1,1],256608),([6,6,2,2,1,1,1,1],-452100),([6,6,2,2,2,2],-132496)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node961040x1048570,node961056x1048570,node1026080x1048570,node698400x1048570,by simp⟩

theorem node256640x262142 : directEndpoint [8,2,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-24024 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node174720x262142 : directEndpoint [8,2,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (12936 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node961152x1048570 : directEndpoint [8,2,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-180180 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,2,1,1],-191268),([8,2,2,2,1,1,1,1],-24024),([8,2,2,2,2,2],12936)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240288x262142,node256640x262142,node174720x262142,by simp⟩

theorem node260224x262142 : directEndpoint [8,4,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (24024 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239744x262142 : directEndpoint [8,4,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (648648 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1026176x1048570 : directEndpoint [8,4,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1345344 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,1,1,1,1],-648648),([8,2,2,2,1,1,1,1],-24024),([8,4,1,1,1,1,1,1],24024),([8,4,2,2,1,1],648648)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node256544x262142,node256640x262142,node260224x262142,node239744x262142,by simp⟩

theorem node174208x262142 : directEndpoint [8,4,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (390000 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node698496x1048570 : directEndpoint [8,4,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-452100 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2,2],-206388),([8,2,2,2,2,2],12936),([8,4,2,2,1,1],648648),([8,4,2,2,2],390000)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174624x262142,node174720x262142,node239744x262142,node174208x262142,by simp⟩

theorem node3844224x4194282 : directEndpoint [8,4,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (1873872 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2,2,1,1],256608),([8,2,2,2,2,2,1,1],-180180),([8,4,2,2,1,1,1,1],-1345344),([8,4,2,2,2,2],-452100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node961056x1048570,node961152x1048570,node1026176x1048570,node698496x1048570,by simp⟩

theorem node254080x262142 : directEndpoint [8,6,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (191268 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1040512x1048570 : directEndpoint [8,6,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-180180 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1,1,1,1],-12936),([8,4,1,1,1,1,1,1],24024),([8,6,1,1,1,1],191268)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node260128x262142,node260224x262142,node254080x262142,by simp⟩

theorem node172160x262142 : directEndpoint [8,6,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (407160 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node958592x1048570 : directEndpoint [8,6,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (256608 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,1,1],206388),([8,4,2,2,1,1],648648),([8,6,1,1,1,1],191268),([8,6,2,2],407160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239648x262142,node239744x262142,node254080x262142,node172160x262142,by simp⟩

theorem node4104320x4194282 : directEndpoint [8,6,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1873872 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,1,1,1,1],-452100),([8,4,2,2,1,1,1,1],-1345344),([8,6,1,1,1,1,1,1],-180180),([8,6,2,2,1,1],256608)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1026080x1048570,node1026176x1048570,node1040512x1048570,node958592x1048570,by simp⟩

theorem node237696x262142 : directEndpoint [8,6,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (600600 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node696448x1048570 : directEndpoint [8,6,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (336700 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2],140140),([8,4,2,2,2],390000),([8,6,2,1,1],600600),([8,6,2,2],407160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174112x262142,node174208x262142,node237696x262142,node172160x262142,by simp⟩

theorem node2793600x4194282 : directEndpoint [8,6,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-504504 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2,2],-132496),([8,4,2,2,2,2],-452100),([8,6,2,2,1,1],256608),([8,6,2,2,2],336700)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node698400x1048570,node698496x1048570,node958592x1048570,node696448x1048570,by simp⟩

theorem node15376512x16777130 : directEndpoint [8,6,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (4756752 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2,2,1,1],504504),([8,4,2,2,2,2,1,1],1873872),([8,6,2,2,1,1,1,1],-1873872),([8,6,2,2,2,2],-504504)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3844128x4194282,node3844224x4194282,node4104320x4194282,node2793600x4194282,by simp⟩

theorem node122822784x134217044 : directEndpoint [8,6,4,3,2,2,1,1] [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-4756752 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2,2,1,1],4756752)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15376512x16777130,by simp⟩

theorem pass134217044 : sourceCheck [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134217044]
  decide +kernel

#print axioms pass134217044
end
end KiwiLean.S0047.FiniteAtlas27
