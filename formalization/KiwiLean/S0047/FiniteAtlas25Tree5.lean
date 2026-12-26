import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas25Data
import KiwiLean.S0047.FiniteAtlas25Tree4

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas25
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node7850x7972 : directEndpoint [2,2,2,2,2,1,1,1] [3,3,3,1,1,1,1] = (5 : ℤ) := by
  decide +kernel

theorem node8144x7972 : directEndpoint [5,2,1,1,1,1,1,1] [3,3,3,1,1,1,1] = (6 : ℤ) := by
  decide +kernel

theorem node5456x7972 : directEndpoint [5,2,2,2,2] [3,3,3,1,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem node62800x63780 : directEndpoint [5,2,2,2,2,1,1,1] [3,3,3,3,1,1,1,1] = (21 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1,1],5),([5,2,1,1,1,1,1,1],6),([5,2,2,2,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7850x7972,node8144x7972,node5456x7972,by simp⟩

theorem node64656x63780 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,3,3,1,1,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem node42128x63780 : directEndpoint [5,3,3,3,2] [3,3,3,3,1,1,1,1] = (14 : ℤ) := by
  decide +kernel

theorem node500880x510244 : directEndpoint [5,3,3,3,2,1,1,1] [3,3,3,3,3,1,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],21),([5,3,3,1,1,1,1,1],-10),([5,3,3,3,2],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x63780,node64656x63780,node42128x63780,by simp⟩

theorem node8136x7972 : directEndpoint [4,3,1,1,1,1,1,1] [3,3,3,1,1,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem node5448x7972 : directEndpoint [4,3,2,2,2] [3,3,3,1,1,1,1] = (-6 : ℤ) := by
  decide +kernel

theorem node62792x63780 : directEndpoint [4,3,2,2,2,1,1,1] [3,3,3,3,1,1,1,1] = (-16 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1,1],5),([4,3,1,1,1,1,1,1],-5),([4,3,2,2,2],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7850x7972,node8136x7972,node5448x7972,by simp⟩

theorem node7696x7972 : directEndpoint [5,5,1,1,1] [3,3,3,1,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem node65040x63780 : directEndpoint [5,5,1,1,1,1,1,1] [3,3,3,3,1,1,1,1] = (21 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],-5),([5,2,1,1,1,1,1,1],6),([5,5,1,1,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x7972,node8144x7972,node7696x7972,by simp⟩

theorem node43536x63780 : directEndpoint [5,5,2,2,2] [3,3,3,3,1,1,1,1] = (32 : ℤ) := by
  decide +kernel

theorem node502288x510244 : directEndpoint [5,5,2,2,2,1,1,1] [3,3,3,3,3,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,1,1,1],-16),([5,2,2,2,2,1,1,1],21),([5,5,1,1,1,1,1,1],21),([5,5,2,2,2],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62792x63780,node62800x63780,node65040x63780,node43536x63780,by simp⟩

theorem node57872x63780 : directEndpoint [5,5,4,1,1] [3,3,3,3,1,1,1,1] = (14 : ℤ) := by
  decide +kernel

theorem node516624x510244 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,3,3,3,1,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-10),([5,5,1,1,1,1,1,1],21),([5,5,4,1,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x63780,node65040x63780,node57872x63780,by simp⟩

theorem node336400x510244 : directEndpoint [5,5,4,3,2] [3,3,3,3,3,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],14),([5,5,2,2,2],32),([5,5,4,1,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x63780,node43536x63780,node57872x63780,by simp⟩

theorem node4006416x4081956 : directEndpoint [5,5,4,3,2,1,1,1] [3,3,3,3,3,3,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],45),([5,5,2,2,2,1,1,1],90),([5,5,4,1,1,1,1,1],45),([5,5,4,3,2],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x510244,node502288x510244,node516624x510244,node336400x510244,by simp⟩

theorem node65152x63780 : directEndpoint [8,2,1,1,1,1,1,1] [3,3,3,3,1,1,1,1] = (12 : ℤ) := by
  decide +kernel

theorem node43648x63780 : directEndpoint [8,2,2,2,2] [3,3,3,3,1,1,1,1] = (21 : ℤ) := by
  decide +kernel

theorem node502400x510244 : directEndpoint [8,2,2,2,2,1,1,1] [3,3,3,3,3,1,1,1,1] = (54 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],21),([8,2,1,1,1,1,1,1],12),([8,2,2,2,2],21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x63780,node65152x63780,node43648x63780,by simp⟩

theorem node58496x63780 : directEndpoint [8,3,3,1,1] [3,3,3,3,1,1,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem node517248x510244 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,3,3,3,1,1,1,1] = (-32 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-10),([8,2,1,1,1,1,1,1],12),([8,3,3,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x63780,node65152x63780,node58496x63780,by simp⟩

theorem node337024x510244 : directEndpoint [8,3,3,3,2] [3,3,3,3,3,1,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],14),([8,2,2,2,2],21),([8,3,3,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x63780,node43648x63780,node58496x63780,by simp⟩

theorem node4007040x4081956 : directEndpoint [8,3,3,3,2,1,1,1] [3,3,3,3,3,3,1,1,1,1] = (176 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],45),([8,2,2,2,2,1,1,1],54),([8,3,3,1,1,1,1,1],-32),([8,3,3,3,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x510244,node502400x510244,node517248x510244,node337024x510244,by simp⟩

theorem node61568x63780 : directEndpoint [8,5,1,1,1] [3,3,3,3,1,1,1,1] = (21 : ℤ) := by
  decide +kernel

theorem node520320x510244 : directEndpoint [8,5,1,1,1,1,1,1] [3,3,3,3,3,1,1,1,1] = (54 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1,1],21),([8,2,1,1,1,1,1,1],12),([8,5,1,1,1],21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65040x63780,node65152x63780,node61568x63780,by simp⟩

theorem node53376x63780 : directEndpoint [8,5,2,1] [3,3,3,3,1,1,1,1] = (-16 : ℤ) := by
  decide +kernel

theorem node348288x510244 : directEndpoint [8,5,2,2,2] [3,3,3,3,3,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],32),([8,2,2,2,2],21),([8,5,1,1,1],21),([8,5,2,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x63780,node43648x63780,node61568x63780,node53376x63780,by simp⟩

theorem node4018304x4081956 : directEndpoint [8,5,2,2,2,1,1,1] [3,3,3,3,3,3,1,1,1,1] = (288 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,1,1,1],90),([8,2,2,2,2,1,1,1],54),([8,5,1,1,1,1,1,1],54),([8,5,2,2,2],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node502288x510244,node502400x510244,node520320x510244,node348288x510244,by simp⟩

theorem node462976x510244 : directEndpoint [8,5,4,1,1] [3,3,3,3,3,1,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],14),([8,3,3,1,1],-10),([8,5,1,1,1],21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x63780,node58496x63780,node61568x63780,by simp⟩

theorem node4132992x4081956 : directEndpoint [8,5,4,1,1,1,1,1] [3,3,3,3,3,3,1,1,1,1] = (176 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],45),([8,3,3,1,1,1,1,1],-32),([8,5,1,1,1,1,1,1],54),([8,5,4,1,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x510244,node517248x510244,node520320x510244,node462976x510244,by simp⟩

theorem node2691200x4081956 : directEndpoint [8,5,4,3,2] [3,3,3,3,3,3,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-60),([8,3,3,3,2],45),([8,5,2,2,2],90),([8,5,4,1,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x510244,node337024x510244,node348288x510244,node462976x510244,by simp⟩

theorem node32051328x32655652 : directEndpoint [8,5,4,3,2,1,1,1] [3,3,3,3,3,3,3,1,1,1,1] = (-1120 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,1,1,1],-240),([8,3,3,3,2,1,1,1],176),([8,5,2,2,2,1,1,1],288),([8,5,4,1,1,1,1,1],176),([8,5,4,3,2],-240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4006416x4081956,node4007040x4081956,node4018304x4081956,node4132992x4081956,node2691200x4081956,by simp⟩

theorem pass32655652 : sourceCheck [3,3,3,3,3,3,3,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node32051328x32655652]
  decide +kernel

theorem node7850x5412 : directEndpoint [2,2,2,2,2,1,1,1] [3,3,3,2,2] = (5 : ℤ) := by
  decide +kernel

theorem node8144x5412 : directEndpoint [5,2,1,1,1,1,1,1] [3,3,3,2,2] = (6 : ℤ) := by
  decide +kernel

theorem node5456x5412 : directEndpoint [5,2,2,2,2] [3,3,3,2,2] = (10 : ℤ) := by
  decide +kernel

theorem node62800x43300 : directEndpoint [5,2,2,2,2,1,1,1] [3,3,3,3,2,2] = (21 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1,1],5),([5,2,1,1,1,1,1,1],6),([5,2,2,2,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7850x5412,node8144x5412,node5456x5412,by simp⟩

theorem node64656x43300 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,3,3,2,2] = (-10 : ℤ) := by
  decide +kernel

theorem node42128x43300 : directEndpoint [5,3,3,3,2] [3,3,3,3,2,2] = (14 : ℤ) := by
  decide +kernel

theorem node500880x346404 : directEndpoint [5,3,3,3,2,1,1,1] [3,3,3,3,3,2,2] = (45 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],21),([5,3,3,1,1,1,1,1],-10),([5,3,3,3,2],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x43300,node64656x43300,node42128x43300,by simp⟩

theorem node8136x5412 : directEndpoint [4,3,1,1,1,1,1,1] [3,3,3,2,2] = (-5 : ℤ) := by
  decide +kernel

theorem node5448x5412 : directEndpoint [4,3,2,2,2] [3,3,3,2,2] = (-6 : ℤ) := by
  decide +kernel

theorem node62792x43300 : directEndpoint [4,3,2,2,2,1,1,1] [3,3,3,3,2,2] = (-16 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1,1],5),([4,3,1,1,1,1,1,1],-5),([4,3,2,2,2],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7850x5412,node8136x5412,node5448x5412,by simp⟩

theorem node7696x5412 : directEndpoint [5,5,1,1,1] [3,3,3,2,2] = (10 : ℤ) := by
  decide +kernel

theorem node65040x43300 : directEndpoint [5,5,1,1,1,1,1,1] [3,3,3,3,2,2] = (21 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],-5),([5,2,1,1,1,1,1,1],6),([5,5,1,1,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x5412,node8144x5412,node7696x5412,by simp⟩

theorem node43536x43300 : directEndpoint [5,5,2,2,2] [3,3,3,3,2,2] = (32 : ℤ) := by
  decide +kernel

theorem node502288x346404 : directEndpoint [5,5,2,2,2,1,1,1] [3,3,3,3,3,2,2] = (90 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,1,1,1],-16),([5,2,2,2,2,1,1,1],21),([5,5,1,1,1,1,1,1],21),([5,5,2,2,2],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62792x43300,node62800x43300,node65040x43300,node43536x43300,by simp⟩

theorem node57872x43300 : directEndpoint [5,5,4,1,1] [3,3,3,3,2,2] = (14 : ℤ) := by
  decide +kernel

theorem node516624x346404 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,3,3,3,2,2] = (45 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-10),([5,5,1,1,1,1,1,1],21),([5,5,4,1,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x43300,node65040x43300,node57872x43300,by simp⟩

theorem node336400x346404 : directEndpoint [5,5,4,3,2] [3,3,3,3,3,2,2] = (-60 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],14),([5,5,2,2,2],32),([5,5,4,1,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x43300,node43536x43300,node57872x43300,by simp⟩

theorem node4006416x2771236 : directEndpoint [5,5,4,3,2,1,1,1] [3,3,3,3,3,3,2,2] = (-240 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],45),([5,5,2,2,2,1,1,1],90),([5,5,4,1,1,1,1,1],45),([5,5,4,3,2],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x346404,node502288x346404,node516624x346404,node336400x346404,by simp⟩

theorem node65152x43300 : directEndpoint [8,2,1,1,1,1,1,1] [3,3,3,3,2,2] = (12 : ℤ) := by
  decide +kernel

theorem node43648x43300 : directEndpoint [8,2,2,2,2] [3,3,3,3,2,2] = (21 : ℤ) := by
  decide +kernel

theorem node502400x346404 : directEndpoint [8,2,2,2,2,1,1,1] [3,3,3,3,3,2,2] = (54 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],21),([8,2,1,1,1,1,1,1],12),([8,2,2,2,2],21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x43300,node65152x43300,node43648x43300,by simp⟩

theorem node58496x43300 : directEndpoint [8,3,3,1,1] [3,3,3,3,2,2] = (-10 : ℤ) := by
  decide +kernel

theorem node517248x346404 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,3,3,3,2,2] = (-32 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-10),([8,2,1,1,1,1,1,1],12),([8,3,3,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x43300,node65152x43300,node58496x43300,by simp⟩

theorem node337024x346404 : directEndpoint [8,3,3,3,2] [3,3,3,3,3,2,2] = (45 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],14),([8,2,2,2,2],21),([8,3,3,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x43300,node43648x43300,node58496x43300,by simp⟩

theorem node4007040x2771236 : directEndpoint [8,3,3,3,2,1,1,1] [3,3,3,3,3,3,2,2] = (176 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],45),([8,2,2,2,2,1,1,1],54),([8,3,3,1,1,1,1,1],-32),([8,3,3,3,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x346404,node502400x346404,node517248x346404,node337024x346404,by simp⟩

theorem node61568x43300 : directEndpoint [8,5,1,1,1] [3,3,3,3,2,2] = (21 : ℤ) := by
  decide +kernel

theorem node520320x346404 : directEndpoint [8,5,1,1,1,1,1,1] [3,3,3,3,3,2,2] = (54 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1,1],21),([8,2,1,1,1,1,1,1],12),([8,5,1,1,1],21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65040x43300,node65152x43300,node61568x43300,by simp⟩

theorem node53376x43300 : directEndpoint [8,5,2,1] [3,3,3,3,2,2] = (-16 : ℤ) := by
  decide +kernel

theorem node348288x346404 : directEndpoint [8,5,2,2,2] [3,3,3,3,3,2,2] = (90 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],32),([8,2,2,2,2],21),([8,5,1,1,1],21),([8,5,2,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x43300,node43648x43300,node61568x43300,node53376x43300,by simp⟩

theorem node4018304x2771236 : directEndpoint [8,5,2,2,2,1,1,1] [3,3,3,3,3,3,2,2] = (288 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,1,1,1],90),([8,2,2,2,2,1,1,1],54),([8,5,1,1,1,1,1,1],54),([8,5,2,2,2],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node502288x346404,node502400x346404,node520320x346404,node348288x346404,by simp⟩

theorem node462976x346404 : directEndpoint [8,5,4,1,1] [3,3,3,3,3,2,2] = (45 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],14),([8,3,3,1,1],-10),([8,5,1,1,1],21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x43300,node58496x43300,node61568x43300,by simp⟩

theorem node4132992x2771236 : directEndpoint [8,5,4,1,1,1,1,1] [3,3,3,3,3,3,2,2] = (176 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],45),([8,3,3,1,1,1,1,1],-32),([8,5,1,1,1,1,1,1],54),([8,5,4,1,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x346404,node517248x346404,node520320x346404,node462976x346404,by simp⟩

theorem node2691200x2771236 : directEndpoint [8,5,4,3,2] [3,3,3,3,3,3,2,2] = (-240 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-60),([8,3,3,3,2],45),([8,5,2,2,2],90),([8,5,4,1,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x346404,node337024x346404,node348288x346404,node462976x346404,by simp⟩

theorem node32051328x22169892 : directEndpoint [8,5,4,3,2,1,1,1] [3,3,3,3,3,3,3,2,2] = (-1120 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,1,1,1],-240),([8,3,3,3,2,1,1,1],176),([8,5,2,2,2,1,1,1],288),([8,5,4,1,1,1,1,1],176),([8,5,4,3,2],-240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4006416x2771236,node4007040x2771236,node4018304x2771236,node4132992x2771236,node2691200x2771236,by simp⟩

theorem pass22169892 : sourceCheck [3,3,3,3,3,3,3,2,2] = true := by
  simp only [sourceCheck,sourceHint,source,node32051328x22169892]
  decide +kernel

theorem node7850x6436 : directEndpoint [2,2,2,2,2,1,1,1] [3,3,3,3,1] = (-4 : ℤ) := by
  decide +kernel

theorem node8144x6436 : directEndpoint [5,2,1,1,1,1,1,1] [3,3,3,3,1] = (-3 : ℤ) := by
  decide +kernel

theorem node5456x6436 : directEndpoint [5,2,2,2,2] [3,3,3,3,1] = (-8 : ℤ) := by
  decide +kernel

theorem node62800x51492 : directEndpoint [5,2,2,2,2,1,1,1] [3,3,3,3,3,1] = (-15 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1,1],-4),([5,2,1,1,1,1,1,1],-3),([5,2,2,2,2],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7850x6436,node8144x6436,node5456x6436,by simp⟩

theorem node64656x51492 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,3,3,3,1] = (5 : ℤ) := by
  decide +kernel

theorem node42128x51492 : directEndpoint [5,3,3,3,2] [3,3,3,3,3,1] = (-10 : ℤ) := by
  decide +kernel

theorem node500880x411940 : directEndpoint [5,3,3,3,2,1,1,1] [3,3,3,3,3,3,1] = (-30 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],-15),([5,3,3,1,1,1,1,1],5),([5,3,3,3,2],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x51492,node64656x51492,node42128x51492,by simp⟩

theorem node8136x6436 : directEndpoint [4,3,1,1,1,1,1,1] [3,3,3,3,1] = (4 : ℤ) := by
  decide +kernel

theorem node5448x6436 : directEndpoint [4,3,2,2,2] [3,3,3,3,1] = (12 : ℤ) := by
  decide +kernel

theorem node62792x51492 : directEndpoint [4,3,2,2,2,1,1,1] [3,3,3,3,3,1] = (20 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1,1],-4),([4,3,1,1,1,1,1,1],4),([4,3,2,2,2],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7850x6436,node8136x6436,node5448x6436,by simp⟩

theorem node7696x6436 : directEndpoint [5,5,1,1,1] [3,3,3,3,1] = (-8 : ℤ) := by
  decide +kernel

theorem node65040x51492 : directEndpoint [5,5,1,1,1,1,1,1] [3,3,3,3,3,1] = (-15 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],4),([5,2,1,1,1,1,1,1],-3),([5,5,1,1,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x6436,node8144x6436,node7696x6436,by simp⟩

theorem node43536x51492 : directEndpoint [5,5,2,2,2] [3,3,3,3,3,1] = (-40 : ℤ) := by
  decide +kernel

theorem node502288x411940 : directEndpoint [5,5,2,2,2,1,1,1] [3,3,3,3,3,3,1] = (-90 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,1,1,1],20),([5,2,2,2,2,1,1,1],-15),([5,5,1,1,1,1,1,1],-15),([5,5,2,2,2],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62792x51492,node62800x51492,node65040x51492,node43536x51492,by simp⟩

theorem node57872x51492 : directEndpoint [5,5,4,1,1] [3,3,3,3,3,1] = (-10 : ℤ) := by
  decide +kernel

theorem node516624x411940 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,3,3,3,3,1] = (-30 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],5),([5,5,1,1,1,1,1,1],-15),([5,5,4,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x51492,node65040x51492,node57872x51492,by simp⟩

theorem node336400x411940 : directEndpoint [5,5,4,3,2] [3,3,3,3,3,3,1] = (60 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-10),([5,5,2,2,2],-40),([5,5,4,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x51492,node43536x51492,node57872x51492,by simp⟩

theorem node4006416x3295524 : directEndpoint [5,5,4,3,2,1,1,1] [3,3,3,3,3,3,3,1] = (210 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],-30),([5,5,2,2,2,1,1,1],-90),([5,5,4,1,1,1,1,1],-30),([5,5,4,3,2],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x411940,node502288x411940,node516624x411940,node336400x411940,by simp⟩

theorem node65152x51492 : directEndpoint [8,2,1,1,1,1,1,1] [3,3,3,3,3,1] = (-6 : ℤ) := by
  decide +kernel

theorem node43648x51492 : directEndpoint [8,2,2,2,2] [3,3,3,3,3,1] = (-15 : ℤ) := by
  decide +kernel

theorem node502400x411940 : directEndpoint [8,2,2,2,2,1,1,1] [3,3,3,3,3,3,1] = (-36 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],-15),([8,2,1,1,1,1,1,1],-6),([8,2,2,2,2],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x51492,node65152x51492,node43648x51492,by simp⟩

theorem node58496x51492 : directEndpoint [8,3,3,1,1] [3,3,3,3,3,1] = (5 : ℤ) := by
  decide +kernel

theorem node517248x411940 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,3,3,3,3,1] = (16 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],5),([8,2,1,1,1,1,1,1],-6),([8,3,3,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x51492,node65152x51492,node58496x51492,by simp⟩

theorem node337024x411940 : directEndpoint [8,3,3,3,2] [3,3,3,3,3,3,1] = (-30 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-10),([8,2,2,2,2],-15),([8,3,3,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x51492,node43648x51492,node58496x51492,by simp⟩

theorem node4007040x3295524 : directEndpoint [8,3,3,3,2,1,1,1] [3,3,3,3,3,3,3,1] = (-112 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],-30),([8,2,2,2,2,1,1,1],-36),([8,3,3,1,1,1,1,1],16),([8,3,3,3,2],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x411940,node502400x411940,node517248x411940,node337024x411940,by simp⟩

theorem node61568x51492 : directEndpoint [8,5,1,1,1] [3,3,3,3,3,1] = (-15 : ℤ) := by
  decide +kernel

theorem node520320x411940 : directEndpoint [8,5,1,1,1,1,1,1] [3,3,3,3,3,3,1] = (-36 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1,1],-15),([8,2,1,1,1,1,1,1],-6),([8,5,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65040x51492,node65152x51492,node61568x51492,by simp⟩

theorem node53376x51492 : directEndpoint [8,5,2,1] [3,3,3,3,3,1] = (20 : ℤ) := by
  decide +kernel

theorem node348288x411940 : directEndpoint [8,5,2,2,2] [3,3,3,3,3,3,1] = (-90 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],-40),([8,2,2,2,2],-15),([8,5,1,1,1],-15),([8,5,2,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x51492,node43648x51492,node61568x51492,node53376x51492,by simp⟩

theorem node4018304x3295524 : directEndpoint [8,5,2,2,2,1,1,1] [3,3,3,3,3,3,3,1] = (-252 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,1,1,1],-90),([8,2,2,2,2,1,1,1],-36),([8,5,1,1,1,1,1,1],-36),([8,5,2,2,2],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node502288x411940,node502400x411940,node520320x411940,node348288x411940,by simp⟩

theorem node462976x411940 : directEndpoint [8,5,4,1,1] [3,3,3,3,3,3,1] = (-30 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],-10),([8,3,3,1,1],5),([8,5,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x51492,node58496x51492,node61568x51492,by simp⟩

theorem node4132992x3295524 : directEndpoint [8,5,4,1,1,1,1,1] [3,3,3,3,3,3,3,1] = (-112 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],-30),([8,3,3,1,1,1,1,1],16),([8,5,1,1,1,1,1,1],-36),([8,5,4,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x411940,node517248x411940,node520320x411940,node462976x411940,by simp⟩

theorem node2691200x3295524 : directEndpoint [8,5,4,3,2] [3,3,3,3,3,3,3,1] = (210 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],60),([8,3,3,3,2],-30),([8,5,2,2,2],-90),([8,5,4,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x411940,node337024x411940,node348288x411940,node462976x411940,by simp⟩

theorem node32051328x26364196 : directEndpoint [8,5,4,3,2,1,1,1] [3,3,3,3,3,3,3,3,1] = (896 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,1,1,1],210),([8,3,3,3,2,1,1,1],-112),([8,5,2,2,2,1,1,1],-252),([8,5,4,1,1,1,1,1],-112),([8,5,4,3,2],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4006416x3295524,node4007040x3295524,node4018304x3295524,node4132992x3295524,node2691200x3295524,by simp⟩

theorem pass26364196 : sourceCheck [3,3,3,3,3,3,3,3,1] = true := by
  simp only [sourceCheck,sourceHint,source,node32051328x26364196]
  decide +kernel

theorem node15700x16378 : directEndpoint [3,2,2,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (666 : ℤ) := by
  decide +kernel

theorem node4052x4094 : directEndpoint [3,2,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-351 : ℤ) := by
  decide +kernel

theorem node4068x4094 : directEndpoint [3,3,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-224 : ℤ) := by
  decide +kernel

theorem node3876x4094 : directEndpoint [3,3,3,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-300 : ℤ) := by
  decide +kernel

theorem node16164x16378 : directEndpoint [3,3,3,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (427 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],-351),([3,3,1,1,1,1,1,1],-224),([3,3,3,1,1,1],-300)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x4094,node4068x4094,node3876x4094,by simp⟩

theorem node10532x16378 : directEndpoint [3,3,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (198 : ℤ) := by
  decide +kernel

theorem node125220x131028 : directEndpoint [3,3,3,3,2,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (437 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,1,1,1],666),([3,3,3,1,1,1,1,1],427),([3,3,3,3,2],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15700x16378,node16164x16378,node10532x16378,by simp⟩

theorem node4072x4094 : directEndpoint [4,2,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-315 : ℤ) := by
  decide +kernel

theorem node3976x4094 : directEndpoint [4,4,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-175 : ℤ) := by
  decide +kernel

theorem node16264x16378 : directEndpoint [4,4,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],-224),([4,2,1,1,1,1,1,1],-315),([4,4,1,1,1,1],-175)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x4094,node4072x4094,node3976x4094,by simp⟩

theorem node2724x4094 : directEndpoint [3,3,2,2,2] [2,1,1,1,1,1,1,1,1,1,1] = (-240 : ℤ) := by
  decide +kernel

theorem node2728x4094 : directEndpoint [4,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1] = (-225 : ℤ) := by
  decide +kernel

theorem node3720x4094 : directEndpoint [4,4,2,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-135 : ℤ) := by
  decide +kernel

theorem node2696x4094 : directEndpoint [4,4,2,2] [2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node10888x16378 : directEndpoint [4,4,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (150 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2],-240),([4,2,2,2,2],-225),([4,4,2,1,1],-135),([4,4,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2724x4094,node2728x4094,node3720x4094,node2696x4094,by simp⟩

theorem node125576x131028 : directEndpoint [4,4,2,2,2,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (-432 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,1,1,1],666),([4,4,1,1,1,1,1,1],84),([4,4,2,2,2],150)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15700x16378,node16264x16378,node10888x16378,by simp⟩

theorem node16200x16378 : directEndpoint [4,3,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (768 : ℤ) := by
  decide +kernel

theorem node14472x16378 : directEndpoint [4,4,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (75 : ℤ) := by
  decide +kernel

theorem node129160x131028 : directEndpoint [4,4,4,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (-182 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],427),([4,3,2,1,1,1,1,1],768),([4,4,1,1,1,1,1,1],84),([4,4,4,1,1],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16378,node16200x16378,node16264x16378,node14472x16378,by simp⟩

theorem node84104x131028 : directEndpoint [4,4,4,3,2] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (-27 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],198),([4,4,2,2,2],150),([4,4,4,1,1],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16378,node10888x16378,node14472x16378,by simp⟩

theorem node1001608x1048228 : directEndpoint [4,4,4,3,2,1,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1,1] = (1024 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,1,1,1],437),([4,4,2,2,2,1,1,1],-432),([4,4,4,1,1,1,1,1],-182),([4,4,4,3,2],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node125220x131028,node125576x131028,node129160x131028,node84104x131028,by simp⟩

theorem node4080x4094 : directEndpoint [5,1,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-90 : ℤ) := by
  decide +kernel

theorem node3984x4094 : directEndpoint [5,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-216 : ℤ) := by
  decide +kernel

theorem node16272x16378 : directEndpoint [5,3,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-98 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],-224),([5,1,1,1,1,1,1,1],-90),([5,3,1,1,1,1],-216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x4094,node4080x4094,node3984x4094,by simp⟩

theorem node10896x16378 : directEndpoint [5,3,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (-105 : ℤ) := by
  decide +kernel

theorem node125584x131028 : directEndpoint [5,3,2,2,2,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (-203 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1,1],-98),([5,3,2,2,2],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16272x16378,node10896x16378,by simp⟩

theorem node15488x16378 : directEndpoint [8,3,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (75 : ℤ) := by
  decide +kernel

theorem node130176x131028 : directEndpoint [8,3,1,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (-23 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1,1],-98),([8,3,1,1,1],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16272x16378,node15488x16378,by simp⟩

theorem node13440x16378 : directEndpoint [8,3,2,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (768 : ℤ) := by
  decide +kernel

theorem node87168x131028 : directEndpoint [8,3,2,2,2] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (-798 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],-105),([8,3,1,1,1],75),([8,3,2,1],768)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x16378,node15488x16378,node13440x16378,by simp⟩

theorem node1004672x1048228 : directEndpoint [8,3,2,2,2,1,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1,1] = (-1024 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,1,1,1],-203),([8,3,1,1,1,1,1,1],-23),([8,3,2,2,2],-798)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node125584x131028,node130176x131028,node87168x131028,by simp⟩

theorem node3920x4094 : directEndpoint [5,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-336 : ℤ) := by
  decide +kernel

theorem node16208x16378 : directEndpoint [5,2,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (75 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],-351),([5,1,1,1,1,1,1,1],-90),([5,2,2,1,1,1],-336)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x4094,node4080x4094,node3920x4094,by simp⟩

theorem node14864x16378 : directEndpoint [5,5,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-105 : ℤ) := by
  decide +kernel

theorem node129552x131028 : directEndpoint [5,5,2,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (-798 : ℤ) := by
  refine certified_endpoint [([4,3,2,1,1,1,1,1],768),([5,2,2,1,1,1,1,1],75),([5,5,2,1,1],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16200x16378,node16208x16378,node14864x16378,by simp⟩

theorem node14976x16378 : directEndpoint [8,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-98 : ℤ) := by
  decide +kernel

theorem node129664x131028 : directEndpoint [8,2,2,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (-23 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],75),([8,2,2,1,1],-98)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x16378,node14976x16378,by simp⟩

theorem node118912x131028 : directEndpoint [8,5,2,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (-203 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1],-105),([8,2,2,1,1],-98)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14864x16378,node14976x16378,by simp⟩

theorem node1036416x1048228 : directEndpoint [8,5,2,1,1,1,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1,1] = (-1024 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],-798),([8,2,2,1,1,1,1,1],-23),([8,5,2,1,1],-203)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x131028,node129664x131028,node118912x131028,by simp⟩

theorem node9360x16378 : directEndpoint [5,3,3,3] [2,2,1,1,1,1,1,1,1,1,1,1] = (75 : ℤ) := by
  decide +kernel

theorem node10768x16378 : directEndpoint [5,5,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (150 : ℤ) := by
  decide +kernel

theorem node8720x16378 : directEndpoint [5,5,4] [2,2,1,1,1,1,1,1,1,1,1,1] = (198 : ℤ) := by
  decide +kernel

theorem node74256x131028 : directEndpoint [5,5,4,3] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (-27 : ℤ) := by
  refine certified_endpoint [([5,3,3,3],75),([5,5,2,2],150),([5,5,4],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9360x16378,node10768x16378,node8720x16378,by simp⟩

theorem node10880x16378 : directEndpoint [8,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (84 : ℤ) := by
  decide +kernel

theorem node9344x16378 : directEndpoint [8,3,3] [2,2,1,1,1,1,1,1,1,1,1,1] = (427 : ℤ) := by
  decide +kernel

theorem node74880x131028 : directEndpoint [8,3,3,3] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (-182 : ℤ) := by
  refine certified_endpoint [([5,3,3,3],75),([8,2,2,2],84),([8,3,2,1],768),([8,3,3],427)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9360x16378,node10880x16378,node13440x16378,node9344x16378,by simp⟩

theorem node12416x16378 : directEndpoint [8,5,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (666 : ℤ) := by
  decide +kernel

theorem node86144x131028 : directEndpoint [8,5,2,2] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (-432 : ℤ) := by
  refine certified_endpoint [([5,5,2,2],150),([8,2,2,2],84),([8,5,1],666)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10768x16378,node10880x16378,node12416x16378,by simp⟩

theorem node69760x131028 : directEndpoint [8,5,4] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (437 : ℤ) := by
  decide +kernel

theorem node594048x1048228 : directEndpoint [8,5,4,3] [3,3,2,2,1,1,1,1,1,1,1,1,1,1] = (1024 : ℤ) := by
  refine certified_endpoint [([5,5,4,3],-27),([8,3,3,3],-182),([8,5,2,2],-432),([8,5,4],437)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node74256x131028,node74880x131028,node86144x131028,node69760x131028,by simp⟩

theorem node32051328x33543312 : directEndpoint [8,5,4,3,2,1,1,1] [5,3,3,2,2,1,1,1,1,1,1,1,1,1,1] = (-4096 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,2,1,1,1],1024),([8,3,2,2,2,1,1,1],-1024),([8,5,2,1,1,1,1,1],-1024),([8,5,4,3],1024)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1001608x1048228,node1004672x1048228,node1036416x1048228,node594048x1048228,by simp⟩

theorem pass33543312 : sourceCheck [5,3,3,2,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node32051328x33543312]
  decide +kernel

#print axioms pass33543312
end
end KiwiLean.S0047.FiniteAtlas25
