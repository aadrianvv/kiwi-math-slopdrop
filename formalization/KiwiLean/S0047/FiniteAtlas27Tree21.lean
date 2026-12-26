import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree20

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node8020x8186 : directEndpoint [3,2,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (294 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node5460x8186 : directEndpoint [3,2,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1] = (111 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30036x32746 : directEndpoint [3,2,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-405 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,1,1,1,1],294),([3,2,2,2,2,2],111)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8020x8186,node5460x8186,by simp⟩

theorem node239908x261972 : directEndpoint [3,3,3,3,2,2,1,1] [3,2,2,2,1,1,1,1,1,1,1,1,1] = (-405 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1,1],-405)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30036x32746,by simp⟩

theorem node240272x261972 : directEndpoint [5,3,2,2,2,2,1,1] [3,2,2,2,1,1,1,1,1,1,1,1,1] = (656 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],656)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32746,by simp⟩

theorem node7952x8186 : directEndpoint [5,4,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-231 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32528x32746 : directEndpoint [5,4,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([5,2,1,1,1,1,1,1],-21),([5,4,1,1,1,1],-231)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8144x8186,node7952x8186,by simp⟩

theorem node7440x8186 : directEndpoint [5,4,2,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-190 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4368x8186 : directEndpoint [5,4,4] [2,2,1,1,1,1,1,1,1,1,1] = (78 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node28944x32746 : directEndpoint [5,4,4,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-156 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],-112),([5,4,2,1,1],-190),([5,4,4],78)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8186,node7440x8186,node4368x8186,by simp⟩

theorem node258320x261972 : directEndpoint [5,4,4,1,1,1,1,1] [3,2,2,2,1,1,1,1,1,1,1,1,1] = (-602 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],656),([5,4,1,1,1,1,1,1],210),([5,4,4,1,1],-156)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32746,node32528x32746,node28944x32746,by simp⟩

theorem node5392x8186 : directEndpoint [5,4,2,2] [2,2,1,1,1,1,1,1,1,1,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node21776x32746 : directEndpoint [5,4,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (185 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],-35),([5,4,2,1,1],-190),([5,4,2,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8186,node7440x8186,node5392x8186,by simp⟩

theorem node168208x261972 : directEndpoint [5,4,4,3,2] [3,2,2,2,1,1,1,1,1,1,1,1,1] = (-29 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],185),([5,4,4,1,1],-156)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x32746,node28944x32746,by simp⟩

theorem node3838224x4191560 : directEndpoint [5,4,4,3,2,2,1,1] [4,3,2,2,2,1,1,1,1,1,1,1,1,1] = (-380 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-405),([5,3,2,2,2,2,1,1],656),([5,4,4,1,1,1,1,1],-602),([5,4,4,3,2],-29)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x261972,node240272x261972,node258320x261972,node168208x261972,by simp⟩

theorem node6436x8186 : directEndpoint [3,3,3,3,1] [2,2,1,1,1,1,1,1,1,1,1] = (78 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node6800x8186 : directEndpoint [5,3,2,2,1] [2,2,1,1,1,1,1,1,1,1,1] = (-190 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node25744x32746 : directEndpoint [5,3,3,3,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (156 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1],78),([5,3,2,2,1],-190),([5,3,3,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6436x8186,node6800x8186,node7312x8186,by simp⟩

theorem node6792x8186 : directEndpoint [4,4,2,2,1] [2,2,1,1,1,1,1,1,1,1,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node27152x32746 : directEndpoint [5,5,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-185 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1],30),([5,3,2,2,1],-190),([5,5,1,1,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6792x8186,node6800x8186,node7696x8186,by simp⟩

theorem node205328x261972 : directEndpoint [5,5,4,3,1] [3,2,2,2,1,1,1,1,1,1,1,1,1] = (29 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],156),([5,5,2,2,1],-185)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32746,node27152x32746,by simp⟩

theorem node27264x32746 : directEndpoint [8,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-210 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x261972 : directEndpoint [8,3,3,3,1] [3,2,2,2,1,1,1,1,1,1,1,1,1] = (602 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],156),([8,2,2,2,1],-210),([8,3,2,1,1],-656)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32746,node27264x32746,node29824x32746,by simp⟩

theorem node237696x261972 : directEndpoint [8,6,2,1,1] [3,2,2,2,1,1,1,1,1,1,1,1,1] = (-656 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x261972 : directEndpoint [8,6,4] [3,2,2,2,1,1,1,1,1,1,1,1,1] = (405 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4191560 : directEndpoint [8,6,4,3,1] [4,3,2,2,2,1,1,1,1,1,1,1,1,1] = (-380 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],29),([8,3,3,3,1],602),([8,6,2,1,1],-656),([8,6,4],405)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x261972,node205952x261972,node237696x261972,node139392x261972,by simp⟩

theorem node122822784x134129936 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,3,2,2,2,1,1,1,1,1,1,1,1,1] = (760 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-380),([8,6,4,3,1],-380)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4191560,node3285120x4191560,by simp⟩

theorem pass134129936 : sourceCheck [5,4,3,2,2,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134129936]
  decide +kernel

theorem node8020x8106 : directEndpoint [3,2,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node5460x8106 : directEndpoint [3,2,2,2,2,2] [2,2,2,2,1,1,1,1,1] = (7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30036x32426 : directEndpoint [3,2,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1] = (-21 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,1,1,1,1],14),([3,2,2,2,2,2],7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8020x8106,node5460x8106,by simp⟩

theorem node239908x259412 : directEndpoint [3,3,3,3,2,2,1,1] [3,2,2,2,2,2,1,1,1,1,1] = (-21 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1,1],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30036x32426,by simp⟩

theorem node240272x259412 : directEndpoint [5,3,2,2,2,2,1,1] [3,2,2,2,2,2,1,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32426,by simp⟩

theorem node7952x8106 : directEndpoint [5,4,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (33 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32528x32426 : directEndpoint [5,4,1,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-54 : ℤ) := by
  refine certified_endpoint [([5,2,1,1,1,1,1,1],-21),([5,4,1,1,1,1],33)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8144x8106,node7952x8106,by simp⟩

theorem node7440x8106 : directEndpoint [5,4,2,1,1] [2,2,2,2,1,1,1,1,1] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4368x8106 : directEndpoint [5,4,4] [2,2,2,2,1,1,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node28944x32426 : directEndpoint [5,4,4,1,1] [2,2,2,2,2,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],-48),([5,4,2,1,1],10),([5,4,4],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8106,node7440x8106,node4368x8106,by simp⟩

theorem node258320x259412 : directEndpoint [5,4,4,1,1,1,1,1] [3,2,2,2,2,2,1,1,1,1,1] = (-34 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],40),([5,4,1,1,1,1,1,1],-54),([5,4,4,1,1],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32426,node32528x32426,node28944x32426,by simp⟩

theorem node5392x8106 : directEndpoint [5,4,2,2] [2,2,2,2,1,1,1,1,1] = (38 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node21776x32426 : directEndpoint [5,4,2,2,2] [2,2,2,2,2,1,1,1,1,1] = (25 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],-3),([5,4,2,1,1],10),([5,4,2,2],38)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8106,node7440x8106,node5392x8106,by simp⟩

theorem node168208x259412 : directEndpoint [5,4,4,3,2] [3,2,2,2,2,2,1,1,1,1,1] = (-85 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],25),([5,4,4,1,1],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x32426,node28944x32426,by simp⟩

theorem node3838224x4150600 : directEndpoint [5,4,4,3,2,2,1,1] [4,3,2,2,2,2,2,1,1,1,1,1] = (-100 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-21),([5,3,2,2,2,2,1,1],40),([5,4,4,1,1,1,1,1],-34),([5,4,4,3,2],-85)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x259412,node240272x259412,node258320x259412,node168208x259412,by simp⟩

theorem node6436x8106 : directEndpoint [3,3,3,3,1] [2,2,2,2,1,1,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node6800x8106 : directEndpoint [5,3,2,2,1] [2,2,2,2,1,1,1,1,1] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node25744x32426 : directEndpoint [5,3,3,3,1] [2,2,2,2,2,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1],-2),([5,3,2,2,1],10),([5,3,3,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6436x8106,node6800x8106,node7312x8106,by simp⟩

theorem node6792x8106 : directEndpoint [4,4,2,2,1] [2,2,2,2,1,1,1,1,1] = (38 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node27152x32426 : directEndpoint [5,5,2,2,1] [2,2,2,2,2,1,1,1,1,1] = (-25 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1],38),([5,3,2,2,1],10),([5,5,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6792x8106,node6800x8106,node7696x8106,by simp⟩

theorem node205328x259412 : directEndpoint [5,5,4,3,1] [3,2,2,2,2,2,1,1,1,1,1] = (85 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],-60),([5,5,2,2,1],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32426,node27152x32426,by simp⟩

theorem node27264x32426 : directEndpoint [8,2,2,2,1] [2,2,2,2,2,1,1,1,1,1] = (54 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x259412 : directEndpoint [8,3,3,3,1] [3,2,2,2,2,2,1,1,1,1,1] = (34 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],-60),([8,2,2,2,1],54),([8,3,2,1,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32426,node27264x32426,node29824x32426,by simp⟩

theorem node237696x259412 : directEndpoint [8,6,2,1,1] [3,2,2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x259412 : directEndpoint [8,6,4] [3,2,2,2,2,2,1,1,1,1,1] = (21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4150600 : directEndpoint [8,6,4,3,1] [4,3,2,2,2,2,2,1,1,1,1,1] = (-100 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],85),([8,3,3,3,1],34),([8,6,2,1,1],-40),([8,6,4],21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x259412,node205952x259412,node237696x259412,node139392x259412,by simp⟩

theorem node122822784x132819216 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,3,2,2,2,2,2,1,1,1,1,1] = (200 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-100),([8,6,4,3,1],-100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4150600,node3285120x4150600,by simp⟩

theorem pass132819216 : sourceCheck [5,4,3,2,2,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132819216]
  decide +kernel

theorem node8020x6826 : directEndpoint [3,2,2,2,1,1,1,1] [2,2,2,2,2,2,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node5460x6826 : directEndpoint [3,2,2,2,2,2] [2,2,2,2,2,2,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node30036x27306 : directEndpoint [3,2,2,2,2,2,1,1] [2,2,2,2,2,2,2,1] = (-21 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,1,1,1,1],6),([3,2,2,2,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8020x6826,node5460x6826,by simp⟩

theorem node239908x218452 : directEndpoint [3,3,3,3,2,2,1,1] [3,2,2,2,2,2,2,2,1] = (-21 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1,1],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30036x27306,by simp⟩

theorem node8100x6826 : directEndpoint [3,3,2,1,1,1,1,1] [2,2,2,2,2,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7824x6826 : directEndpoint [5,3,2,1,1,1] [2,2,2,2,2,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32400x27306 : directEndpoint [5,3,2,1,1,1,1,1] [2,2,2,2,2,2,2,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],0),([5,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x6826,node7824x6826,by simp⟩

theorem node240272x218452 : directEndpoint [5,3,2,2,2,2,1,1] [3,2,2,2,2,2,2,2,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x27306,by simp⟩

theorem node8144x6826 : directEndpoint [5,2,1,1,1,1,1,1] [2,2,2,2,2,2,1] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7952x6826 : directEndpoint [5,4,1,1,1,1] [2,2,2,2,2,2,1] = (9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32528x27306 : directEndpoint [5,4,1,1,1,1,1,1] [2,2,2,2,2,2,2,1] = (-14 : ℤ) := by
  refine certified_endpoint [([5,2,1,1,1,1,1,1],-5),([5,4,1,1,1,1],9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8144x6826,node7952x6826,by simp⟩

theorem node7312x6826 : directEndpoint [5,3,3,1,1] [2,2,2,2,2,2,1] = (80 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7440x6826 : directEndpoint [5,4,2,1,1] [2,2,2,2,2,2,1] = (-30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4368x6826 : directEndpoint [5,4,4] [2,2,2,2,2,2,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node28944x27306 : directEndpoint [5,4,4,1,1] [2,2,2,2,2,2,2,1] = (-140 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],80),([5,4,2,1,1],-30),([5,4,4],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x6826,node7440x6826,node4368x6826,by simp⟩

theorem node258320x218452 : directEndpoint [5,4,4,1,1,1,1,1] [3,2,2,2,2,2,2,2,1] = (-154 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],0),([5,4,1,1,1,1,1,1],-14),([5,4,4,1,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x27306,node32528x27306,node28944x27306,by simp⟩

theorem node5456x6826 : directEndpoint [5,2,2,2,2] [2,2,2,2,2,2,1] = (45 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node5392x6826 : directEndpoint [5,4,2,2] [2,2,2,2,2,2,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node21776x27306 : directEndpoint [5,4,2,2,2] [2,2,2,2,2,2,2,1] = (105 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],45),([5,4,2,1,1],-30),([5,4,2,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x6826,node7440x6826,node5392x6826,by simp⟩

theorem node168208x218452 : directEndpoint [5,4,4,3,2] [3,2,2,2,2,2,2,2,1] = (35 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],105),([5,4,4,1,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x27306,node28944x27306,by simp⟩

theorem node3838224x3495240 : directEndpoint [5,4,4,3,2,2,1,1] [4,3,2,2,2,2,2,2,2,1] = (-140 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-21),([5,3,2,2,2,2,1,1],0),([5,4,4,1,1,1,1,1],-154),([5,4,4,3,2],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x218452,node240272x218452,node258320x218452,node168208x218452,by simp⟩

theorem node6436x6826 : directEndpoint [3,3,3,3,1] [2,2,2,2,2,2,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node6800x6826 : directEndpoint [5,3,2,2,1] [2,2,2,2,2,2,1] = (-30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node25744x27306 : directEndpoint [5,3,3,3,1] [2,2,2,2,2,2,2,1] = (140 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1],30),([5,3,2,2,1],-30),([5,3,3,1,1],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6436x6826,node6800x6826,node7312x6826,by simp⟩

theorem node6792x6826 : directEndpoint [4,4,2,2,1] [2,2,2,2,2,2,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node7696x6826 : directEndpoint [5,5,1,1,1] [2,2,2,2,2,2,1] = (45 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node27152x27306 : directEndpoint [5,5,2,2,1] [2,2,2,2,2,2,2,1] = (-105 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1],30),([5,3,2,2,1],-30),([5,5,1,1,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6792x6826,node6800x6826,node7696x6826,by simp⟩

theorem node205328x218452 : directEndpoint [5,5,4,3,1] [3,2,2,2,2,2,2,2,1] = (-35 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],140),([5,5,2,2,1],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x27306,node27152x27306,by simp⟩

theorem node27264x27306 : directEndpoint [8,2,2,2,1] [2,2,2,2,2,2,2,1] = (14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x27306 : directEndpoint [8,3,2,1,1] [2,2,2,2,2,2,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x218452 : directEndpoint [8,3,3,3,1] [3,2,2,2,2,2,2,2,1] = (154 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],140),([8,2,2,2,1],14),([8,3,2,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x27306,node27264x27306,node29824x27306,by simp⟩

theorem node237696x218452 : directEndpoint [8,6,2,1,1] [3,2,2,2,2,2,2,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x218452 : directEndpoint [8,6,4] [3,2,2,2,2,2,2,2,1] = (21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x3495240 : directEndpoint [8,6,4,3,1] [4,3,2,2,2,2,2,2,2,1] = (-140 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-35),([8,3,3,3,1],154),([8,6,2,1,1],0),([8,6,4],21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x218452,node205952x218452,node237696x218452,node139392x218452,by simp⟩

theorem node122822784x111847696 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,3,2,2,2,2,2,2,2,1] = (280 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-140),([8,6,4,3,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3495240,node3285120x3495240,by simp⟩

theorem pass111847696 : sourceCheck [5,4,3,2,2,2,2,2,2,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x111847696]
  decide +kernel

theorem node239908x262056 : directEndpoint [3,3,3,3,2,2,1,1] [4,2,2,1,1,1,1,1,1,1,1,1,1] = (452 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],173),([3,3,3,1,1,1,1,1],427),([3,3,3,3,2],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16378,node16164x16378,node10532x16378,by simp⟩

theorem node240272x262056 : directEndpoint [5,3,2,2,2,2,1,1] [4,2,2,1,1,1,1,1,1,1,1,1,1] = (-180 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],173),([5,3,1,1,1,1,1,1],-98),([5,3,2,2,2],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16378,node16272x16378,node10896x16378,by simp⟩

theorem node258320x262056 : directEndpoint [5,4,4,1,1,1,1,1] [4,2,2,1,1,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],427),([5,3,1,1,1,1,1,1],-98),([5,4,4,1],273)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16378,node16272x16378,node12560x16378,by simp⟩

theorem node168208x262056 : directEndpoint [5,4,4,3,2] [4,2,2,1,1,1,1,1,1,1,1,1,1] = (-180 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],198),([5,3,2,2,2],-105),([5,4,4,1],273)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16378,node10896x16378,node12560x16378,by simp⟩

theorem node3838224x4192904 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,2,2,1,1,1,1,1,1,1,1,1,1] = (344 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],452),([5,3,2,2,2,2,1,1],-180),([5,4,4,1,1,1,1,1],252),([5,4,4,3,2],-180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x262056,node240272x262056,node258320x262056,node168208x262056,by simp⟩

theorem node205328x262056 : directEndpoint [5,5,4,3,1] [4,2,2,1,1,1,1,1,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],273),([5,5,2,1,1],-105),([5,5,4],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x16378,node14864x16378,node8720x16378,by simp⟩

theorem node205952x262056 : directEndpoint [8,3,3,3,1] [4,2,2,1,1,1,1,1,1,1,1,1,1] = (-252 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],273),([8,2,2,1,1],-98),([8,3,3],427)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x16378,node14976x16378,node9344x16378,by simp⟩

theorem node8320x16378 : directEndpoint [8,6] [2,2,1,1,1,1,1,1,1,1,1,1] = (173 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x262056 : directEndpoint [8,6,2,1,1] [4,2,2,1,1,1,1,1,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1],-105),([8,2,2,1,1],-98),([8,6],173)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14864x16378,node14976x16378,node8320x16378,by simp⟩

theorem node139392x262056 : directEndpoint [8,6,4] [4,2,2,1,1,1,1,1,1,1,1,1,1] = (-452 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4192904 : directEndpoint [8,6,4,3,1] [4,4,2,2,1,1,1,1,1,1,1,1,1,1] = (344 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],180),([8,3,3,3,1],-252),([8,6,2,1,1],180),([8,6,4],-452)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x262056,node205952x262056,node237696x262056,node139392x262056,by simp⟩

theorem node122822784x134172944 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,2,2,1,1,1,1,1,1,1,1,1,1] = (-688 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],344),([8,6,4,3,1],344)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4192904,node3285120x4192904,by simp⟩

theorem pass134172944 : sourceCheck [5,4,4,2,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134172944]
  decide +kernel

theorem node239908x260776 : directEndpoint [3,3,3,3,2,2,1,1] [4,2,2,2,2,1,1,1,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],33),([3,3,3,1,1,1,1,1],39),([3,3,3,3,2],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16298,node16164x16298,node10532x16298,by simp⟩

theorem node240272x260776 : directEndpoint [5,3,2,2,2,2,1,1] [4,2,2,2,2,1,1,1,1,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],33),([5,3,1,1,1,1,1,1],14),([5,3,2,2,2],19)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16298,node16272x16298,node10896x16298,by simp⟩

theorem node258320x260776 : directEndpoint [5,4,4,1,1,1,1,1] [4,2,2,2,2,1,1,1,1,1,1] = (52 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],39),([5,3,1,1,1,1,1,1],14),([5,4,4,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16298,node16272x16298,node12560x16298,by simp⟩

theorem node168208x260776 : directEndpoint [5,4,4,3,2] [4,2,2,2,2,1,1,1,1,1,1] = (52 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],6),([5,3,2,2,2],19),([5,4,4,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16298,node10896x16298,node12560x16298,by simp⟩

theorem node3838224x4172424 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,2,2,2,2,1,1,1,1,1,1] = (88 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],12),([5,3,2,2,2,2,1,1],-28),([5,4,4,1,1,1,1,1],52),([5,4,4,3,2],52)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x260776,node240272x260776,node258320x260776,node168208x260776,by simp⟩

theorem node205328x260776 : directEndpoint [5,5,4,3,1] [4,2,2,2,2,1,1,1,1,1,1] = (-52 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],-27),([5,5,2,1,1],19),([5,5,4],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x16298,node14864x16298,node8720x16298,by simp⟩

theorem node205952x260776 : directEndpoint [8,3,3,3,1] [4,2,2,2,2,1,1,1,1,1,1] = (-52 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],-27),([8,2,2,1,1],14),([8,3,3],39)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x16298,node14976x16298,node9344x16298,by simp⟩

theorem node8320x16298 : directEndpoint [8,6] [2,2,2,2,1,1,1,1,1,1] = (33 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x260776 : directEndpoint [8,6,2,1,1] [4,2,2,2,2,1,1,1,1,1,1] = (28 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1],19),([8,2,2,1,1],14),([8,6],33)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14864x16298,node14976x16298,node8320x16298,by simp⟩

theorem node139392x260776 : directEndpoint [8,6,4] [4,2,2,2,2,1,1,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4172424 : directEndpoint [8,6,4,3,1] [4,4,2,2,2,2,1,1,1,1,1,1] = (88 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-52),([8,3,3,3,1],-52),([8,6,2,1,1],28),([8,6,4],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x260776,node205952x260776,node237696x260776,node139392x260776,by simp⟩

theorem node122822784x133517584 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,2,2,2,2,1,1,1,1,1,1] = (-176 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],88),([8,6,4,3,1],88)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4172424,node3285120x4172424,by simp⟩

theorem pass133517584 : sourceCheck [5,4,4,2,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133517584]
  decide +kernel

#print axioms pass133517584
end
end KiwiLean.S0047.FiniteAtlas27
