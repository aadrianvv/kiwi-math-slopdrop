import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas25Data

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas25
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node125220x131070 : directEndpoint [3,3,3,3,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-62062 : ℤ) := by
  decide +kernel

theorem node125584x131070 : directEndpoint [5,3,2,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-230230 : ℤ) := by
  decide +kernel

theorem node107664x131070 : directEndpoint [5,3,3,3,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-132132 : ℤ) := by
  decide +kernel

theorem node500880x524282 : directEndpoint [5,3,3,3,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (300300 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,1,1,1],-62062),([5,3,2,2,2,1,1,1],-230230),([5,3,3,3,2,1],-132132)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node125220x131070,node125584x131070,node107664x131070,by simp⟩

theorem node125576x131070 : directEndpoint [4,4,2,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-156000 : ℤ) := by
  decide +kernel

theorem node129552x131070 : directEndpoint [5,5,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-70980 : ℤ) := by
  decide +kernel

theorem node109072x131070 : directEndpoint [5,5,2,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-50050 : ℤ) := by
  decide +kernel

theorem node502288x524282 : directEndpoint [5,5,2,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (46800 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,1,1,1],-156000),([5,3,2,2,2,1,1,1],-230230),([5,5,2,1,1,1,1,1],-70980),([5,5,2,2,2,1],-50050)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node125576x131070,node125584x131070,node129552x131070,node109072x131070,by simp⟩

theorem node129160x131070 : directEndpoint [4,4,4,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-48412 : ℤ) := by
  decide +kernel

theorem node123408x131070 : directEndpoint [5,5,4,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (8008 : ℤ) := by
  decide +kernel

theorem node516624x524282 : directEndpoint [5,5,4,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-30576 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1,1],-48412),([5,5,2,1,1,1,1,1],-70980),([5,5,4,1,1,1],8008)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129160x131070,node129552x131070,node123408x131070,by simp⟩

theorem node336400x524282 : directEndpoint [5,5,4,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (60060 : ℤ) := by
  decide +kernel

theorem node4006416x4194260 : directEndpoint [5,5,4,3,2,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-256464 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],300300),([5,5,2,2,2,1,1,1],46800),([5,5,4,1,1,1,1,1],-30576),([5,5,4,3,2],60060)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x524282,node502288x524282,node516624x524282,node336400x524282,by simp⟩

theorem node125600x131070 : directEndpoint [6,2,2,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-73150 : ℤ) := by
  decide +kernel

theorem node129664x131070 : directEndpoint [8,2,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-2002 : ℤ) := by
  decide +kernel

theorem node109184x131070 : directEndpoint [8,2,2,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (20580 : ℤ) := by
  decide +kernel

theorem node502400x524282 : directEndpoint [8,2,2,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-91728 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,1,1,1],-73150),([8,2,2,1,1,1,1,1],-2002),([8,2,2,2,2,1],20580)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node125600x131070,node129664x131070,node109184x131070,by simp⟩

theorem node129312x131070 : directEndpoint [6,3,3,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-100100 : ℤ) := by
  decide +kernel

theorem node130176x131070 : directEndpoint [8,3,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (2002 : ℤ) := by
  decide +kernel

theorem node124032x131070 : directEndpoint [8,3,3,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (100100 : ℤ) := by
  decide +kernel

theorem node517248x524282 : directEndpoint [8,3,3,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-196196 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1,1,1,1],-100100),([8,2,2,1,1,1,1,1],-2002),([8,3,1,1,1,1,1,1],2002),([8,3,3,1,1,1],100100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129312x131070,node129664x131070,node130176x131070,node124032x131070,by simp⟩

theorem node337024x524282 : directEndpoint [8,3,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-30576 : ℤ) := by
  decide +kernel

theorem node4007040x4194260 : directEndpoint [8,3,3,3,2,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (374192 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],300300),([8,2,2,2,2,1,1,1],-91728),([8,3,3,1,1,1,1,1],-196196),([8,3,3,3,2],-30576)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x524282,node502400x524282,node517248x524282,node337024x524282,by simp⟩

theorem node130080x131070 : directEndpoint [6,5,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-20580 : ℤ) := by
  decide +kernel

theorem node127104x131070 : directEndpoint [8,5,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (73150 : ℤ) := by
  decide +kernel

theorem node520320x524282 : directEndpoint [8,5,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-91728 : ℤ) := by
  refine certified_endpoint [([6,5,1,1,1,1,1,1],-20580),([8,3,1,1,1,1,1,1],2002),([8,5,1,1,1,1],73150)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node130080x131070,node130176x131070,node127104x131070,by simp⟩

theorem node87072x131070 : directEndpoint [6,5,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (50050 : ℤ) := by
  decide +kernel

theorem node87168x131070 : directEndpoint [8,3,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (70980 : ℤ) := by
  decide +kernel

theorem node118912x131070 : directEndpoint [8,5,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (230230 : ℤ) := by
  decide +kernel

theorem node86144x131070 : directEndpoint [8,5,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (156000 : ℤ) := by
  decide +kernel

theorem node348288x524282 : directEndpoint [8,5,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (46800 : ℤ) := by
  refine certified_endpoint [([6,5,2,2,2],50050),([8,3,2,2,2],70980),([8,5,2,1,1],230230),([8,5,2,2],156000)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87072x131070,node87168x131070,node118912x131070,node86144x131070,by simp⟩

theorem node4018304x4194260 : directEndpoint [8,5,2,2,2,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-89856 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,1,1,1],46800),([8,2,2,2,2,1,1,1],-91728),([8,5,1,1,1,1,1,1],-91728),([8,5,2,2,2],46800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node502288x524282,node502400x524282,node520320x524282,node348288x524282,by simp⟩

theorem node462976x524282 : directEndpoint [8,5,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (300300 : ℤ) := by
  decide +kernel

theorem node4132992x4194260 : directEndpoint [8,5,4,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (374192 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],-30576),([8,3,3,1,1,1,1,1],-196196),([8,5,1,1,1,1,1,1],-91728),([8,5,4,1,1],300300)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x524282,node517248x524282,node520320x524282,node462976x524282,by simp⟩

theorem node2691200x4194260 : directEndpoint [8,5,4,3,2] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-256464 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],60060),([8,3,3,3,2],-30576),([8,5,2,2,2],46800),([8,5,4,1,1],300300)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x524282,node337024x524282,node348288x524282,node462976x524282,by simp⟩

theorem node32051328x33554084 : directEndpoint [8,5,4,3,2,1,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1171456 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,1,1,1],-256464),([8,3,3,3,2,1,1,1],374192),([8,5,2,2,2,1,1,1],-89856),([8,5,4,1,1,1,1,1],374192),([8,5,4,3,2],-256464)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4006416x4194260,node4007040x4194260,node4018304x4194260,node4132992x4194260,node2691200x4194260,by simp⟩

theorem pass33554084 : sourceCheck [3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node32051328x33554084]
  decide +kernel

#print axioms pass33554084
end
end KiwiLean.S0047.FiniteAtlas25
