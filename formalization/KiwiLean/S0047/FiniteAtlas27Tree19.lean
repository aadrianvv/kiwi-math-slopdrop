import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree18

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node15632x16378 : directEndpoint [5,4,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-861 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x65514 : directEndpoint [5,4,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (936 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],75),([5,4,2,1,1,1],-861)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x16378,node15632x16378,by simp⟩

theorem node12560x16378 : directEndpoint [5,4,4,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (273 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node61712x65514 : directEndpoint [5,4,4,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-702 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1],-432),([5,4,2,1,1,1],-861),([5,4,4,1],273)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15504x16378,node15632x16378,node12560x16378,by simp⟩

theorem node258320x262058 : directEndpoint [5,4,4,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (952 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],686),([5,4,2,1,1,1,1,1],936),([5,4,4,1,1,1],-702)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65514,node64784x65514,node61712x65514,by simp⟩

theorem node37136x65514 : directEndpoint [5,4,4,3] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (198 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node233744x262058 : directEndpoint [5,4,4,3,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1188 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1,1],288),([5,4,4,1,1,1],-702),([5,4,4,3],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node58512x65514,node61712x65514,node37136x65514,by simp⟩

theorem node1020176x1048234 : directEndpoint [5,4,4,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (4040 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1,1,1,1],-1900),([5,4,4,1,1,1,1,1],952),([5,4,4,3,1,1],-1188)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node255120x262058,node258320x262058,node233744x262058,by simp⟩

theorem node168208x262058 : directEndpoint [5,4,4,3,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-180 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],378),([5,4,4,3],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65514,node37136x65514,by simp⟩

theorem node692496x1048234 : directEndpoint [5,4,4,3,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2160 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2],-1152),([5,4,4,3,1,1],-1188),([5,4,4,3,2],-180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node173200x262058,node233744x262058,node168208x262058,by simp⟩

theorem node3838224x4192938 : directEndpoint [5,4,4,3,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-15720 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],9520),([5,4,4,3,1,1,1,1],4040),([5,4,4,3,2,2],2160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048234,node1020176x1048234,node692496x1048234,by simp⟩

theorem node12872x16378 : directEndpoint [4,3,3,3,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (273 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node51336x65514 : directEndpoint [4,4,4,3,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-198 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],273),([4,4,4,1,1],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x16378,node14472x16378,by simp⟩

theorem node205328x262058 : directEndpoint [5,5,4,3,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-180 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1],-198),([5,5,4,1,1],-378)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51336x65514,node57872x65514,by simp⟩

theorem node13600x16378 : directEndpoint [6,3,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-861 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node51488x65514 : directEndpoint [6,3,3,3,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (702 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],273),([6,3,2,2,1],-861),([6,3,3,1,1],-432)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x16378,node13600x16378,node14624x16378,by simp⟩

theorem node205344x262058 : directEndpoint [6,4,4,3,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1188 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1],-198),([6,3,3,3,1],702),([6,4,4,1,1],-288)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51336x65514,node51488x65514,node57888x65514,by simp⟩

theorem node821280x1048234 : directEndpoint [6,6,4,3,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-2160 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-180),([6,4,4,3,1],-1188),([6,6,4,1,1],-1152)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x262058,node205344x262058,node231456x262058,by simp⟩

theorem node54400x65514 : directEndpoint [8,3,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-936 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1],-861),([8,3,1,1,1],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13600x16378,node15488x16378,by simp⟩

theorem node205952x262058 : directEndpoint [8,3,3,3,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (952 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1],702),([8,3,2,2,1],-936),([8,3,3,1,1],-686)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51488x65514,node54400x65514,node58496x65514,by simp⟩

theorem node821376x1048234 : directEndpoint [8,4,4,3,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-4040 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,1],-1188),([8,3,3,3,1],952),([8,4,4,1,1],-1900)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205344x262058,node205952x262058,node231552x262058,by simp⟩

theorem node3285120x4192938 : directEndpoint [8,6,4,3,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-15720 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,1],-2160),([8,4,4,3,1],-4040),([8,6,4,1,1],-9520)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node821280x1048234,node821376x1048234,node925824x1048234,by simp⟩

theorem node122822784x134174032 : directEndpoint [8,6,4,3,2,2,1,1] [5,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (31440 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-15720),([8,6,4,3,1],-15720)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4192938,node3285120x4192938,by simp⟩

theorem pass134174032 : sourceCheck [5,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134174032]
  decide +kernel

theorem node15632x16298 : directEndpoint [5,4,2,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (63 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x65194 : directEndpoint [5,4,2,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-160 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],-97),([5,4,2,1,1,1],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x16298,node15632x16298,by simp⟩

theorem node12560x16298 : directEndpoint [5,4,4,1] [2,2,2,2,1,1,1,1,1,1] = (-27 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node61712x65194 : directEndpoint [5,4,4,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (170 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1],-80),([5,4,2,1,1,1],63),([5,4,4,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15504x16298,node15632x16298,node12560x16298,by simp⟩

theorem node258320x260778 : directEndpoint [5,4,4,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],230),([5,4,2,1,1,1,1,1],-160),([5,4,4,1,1,1],170)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65194,node64784x65194,node61712x65194,by simp⟩

theorem node37136x65194 : directEndpoint [5,4,4,3] [2,2,2,2,2,1,1,1,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node233744x260778 : directEndpoint [5,4,4,3,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1,1],0),([5,4,4,1,1,1],170),([5,4,4,3],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node58512x65194,node61712x65194,node37136x65194,by simp⟩

theorem node1020176x1043114 : directEndpoint [5,4,4,3,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-840 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1,1,1,1],100),([5,4,4,1,1,1,1,1],-560),([5,4,4,3,1,1],180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node255120x260778,node258320x260778,node233744x260778,by simp⟩

theorem node168208x260778 : directEndpoint [5,4,4,3,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-30),([5,4,4,3],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65194,node37136x65194,by simp⟩

theorem node692496x1043114 : directEndpoint [5,4,4,3,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2],-160),([5,4,4,3,1,1],180),([5,4,4,3,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node173200x260778,node233744x260778,node168208x260778,by simp⟩

theorem node3838224x4172458 : directEndpoint [5,4,4,3,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],560),([5,4,4,3,1,1,1,1],-840),([5,4,4,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1043114,node1020176x1043114,node692496x1043114,by simp⟩

theorem node12872x16298 : directEndpoint [4,3,3,3,1] [2,2,2,2,1,1,1,1,1,1] = (-27 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node51336x65194 : directEndpoint [4,4,4,3,1] [2,2,2,2,2,1,1,1,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],-27),([4,4,4,1,1],-17)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x16298,node14472x16298,by simp⟩

theorem node205328x260778 : directEndpoint [5,5,4,3,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1],10),([5,5,4,1,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51336x65194,node57872x65194,by simp⟩

theorem node13600x16298 : directEndpoint [6,3,2,2,1] [2,2,2,2,1,1,1,1,1,1] = (63 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node51488x65194 : directEndpoint [6,3,3,3,1] [2,2,2,2,2,1,1,1,1,1,1] = (-170 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],-27),([6,3,2,2,1],63),([6,3,3,1,1],-80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x16298,node13600x16298,node14624x16298,by simp⟩

theorem node205344x260778 : directEndpoint [6,4,4,3,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1],10),([6,3,3,3,1],-170),([6,4,4,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51336x65194,node51488x65194,node57888x65194,by simp⟩

theorem node821280x1043114 : directEndpoint [6,6,4,3,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],20),([6,4,4,3,1],180),([6,6,4,1,1],-160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x260778,node205344x260778,node231456x260778,by simp⟩

theorem node54400x65194 : directEndpoint [8,3,2,2,1] [2,2,2,2,2,1,1,1,1,1,1] = (160 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1],63),([8,3,1,1,1],-97)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13600x16298,node15488x16298,by simp⟩

theorem node205952x260778 : directEndpoint [8,3,3,3,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1],-170),([8,3,2,2,1],160),([8,3,3,1,1],-230)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51488x65194,node54400x65194,node58496x65194,by simp⟩

theorem node821376x1043114 : directEndpoint [8,4,4,3,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (840 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,1],180),([8,3,3,3,1],-560),([8,4,4,1,1],100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205344x260778,node205952x260778,node231552x260778,by simp⟩

theorem node3285120x4172458 : directEndpoint [8,6,4,3,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,1],0),([8,4,4,3,1],840),([8,6,4,1,1],-560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node821280x1043114,node821376x1043114,node925824x1043114,by simp⟩

theorem node122822784x133518672 : directEndpoint [8,6,4,3,2,2,1,1] [5,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],280),([8,6,4,3,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4172458,node3285120x4172458,by simp⟩

theorem pass133518672 : sourceCheck [5,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133518672]
  decide +kernel

theorem node15632x15018 : directEndpoint [5,4,2,1,1,1] [2,2,2,2,2,2,1,1] = (-21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x60074 : directEndpoint [5,4,2,1,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1,1],35),([5,4,2,1,1,1],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16208x15018,node15632x15018,by simp⟩

theorem node12560x15018 : directEndpoint [5,4,4,1] [2,2,2,2,2,2,1,1] = (25 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node61712x60074 : directEndpoint [5,4,4,1,1,1] [2,2,2,2,2,2,2,1,1] = (-126 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1],80),([5,4,2,1,1,1],-21),([5,4,4,1],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15504x15018,node15632x15018,node12560x15018,by simp⟩

theorem node258320x240298 : directEndpoint [5,4,4,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (392 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-210),([5,4,2,1,1,1,1,1],56),([5,4,4,1,1,1],-126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x60074,node64784x60074,node61712x60074,by simp⟩

theorem node37136x60074 : directEndpoint [5,4,4,3] [2,2,2,2,2,2,2,1,1] = (70 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node233744x240298 : directEndpoint [5,4,4,3,1,1] [2,2,2,2,2,2,2,2,1,1] = (-420 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1,1],224),([5,4,4,1,1,1],-126),([5,4,4,3],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node58512x60074,node61712x60074,node37136x60074,by simp⟩

theorem node1020176x961194 : directEndpoint [5,4,4,3,1,1,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (1512 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1,1,1,1],-700),([5,4,4,1,1,1,1,1],392),([5,4,4,3,1,1],-420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node255120x240298,node258320x240298,node233744x240298,by simp⟩

theorem node168208x240298 : directEndpoint [5,4,4,3,2] [2,2,2,2,2,2,2,2,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-70),([5,4,4,3],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x60074,node37136x60074,by simp⟩

theorem node692496x961194 : directEndpoint [5,4,4,3,2,2] [2,2,2,2,2,2,2,2,2,1,1] = (1008 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2],-448),([5,4,4,3,1,1],-420),([5,4,4,3,2],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node173200x240298,node233744x240298,node168208x240298,by simp⟩

theorem node3838224x3844778 : directEndpoint [5,4,4,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-4200 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],1680),([5,4,4,3,1,1,1,1],1512),([5,4,4,3,2,2],1008)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x961194,node1020176x961194,node692496x961194,by simp⟩

theorem node12872x15018 : directEndpoint [4,3,3,3,1] [2,2,2,2,2,2,1,1] = (25 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node51336x60074 : directEndpoint [4,4,4,3,1] [2,2,2,2,2,2,2,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],25),([4,4,4,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x15018,node14472x15018,by simp⟩

theorem node205328x240298 : directEndpoint [5,5,4,3,1] [2,2,2,2,2,2,2,2,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1],-70),([5,5,4,1,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51336x60074,node57872x60074,by simp⟩

theorem node13600x15018 : directEndpoint [6,3,2,2,1] [2,2,2,2,2,2,1,1] = (-21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node51488x60074 : directEndpoint [6,3,3,3,1] [2,2,2,2,2,2,2,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],25),([6,3,2,2,1],-21),([6,3,3,1,1],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x15018,node13600x15018,node14624x15018,by simp⟩

theorem node205344x240298 : directEndpoint [6,4,4,3,1] [2,2,2,2,2,2,2,2,1,1] = (-420 : ℤ) := by
  refine certified_endpoint [([4,4,4,3,1],-70),([6,3,3,3,1],126),([6,4,4,1,1],-224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51336x60074,node51488x60074,node57888x60074,by simp⟩

theorem node821280x961194 : directEndpoint [6,6,4,3,1] [2,2,2,2,2,2,2,2,2,1,1] = (-1008 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],140),([6,4,4,3,1],-420),([6,6,4,1,1],-448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x240298,node205344x240298,node231456x240298,by simp⟩

theorem node54400x60074 : directEndpoint [8,3,2,2,1] [2,2,2,2,2,2,2,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1],-21),([8,3,1,1,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13600x15018,node15488x15018,by simp⟩

theorem node205952x240298 : directEndpoint [8,3,3,3,1] [2,2,2,2,2,2,2,2,1,1] = (392 : ℤ) := by
  refine certified_endpoint [([6,3,3,3,1],126),([8,3,2,2,1],-56),([8,3,3,1,1],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51488x60074,node54400x60074,node58496x60074,by simp⟩

theorem node821376x961194 : directEndpoint [8,4,4,3,1] [2,2,2,2,2,2,2,2,2,1,1] = (-1512 : ℤ) := by
  refine certified_endpoint [([6,4,4,3,1],-420),([8,3,3,3,1],392),([8,4,4,1,1],-700)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205344x240298,node205952x240298,node231552x240298,by simp⟩

theorem node3285120x3844778 : directEndpoint [8,6,4,3,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-4200 : ℤ) := by
  refine certified_endpoint [([6,6,4,3,1],-1008),([8,4,4,3,1],-1512),([8,6,4,1,1],-1680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node821280x961194,node821376x961194,node925824x961194,by simp⟩

theorem node122822784x123032912 : directEndpoint [8,6,4,3,2,2,1,1] [5,2,2,2,2,2,2,2,2,2,2,1,1] = (8400 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-4200),([8,6,4,3,1],-4200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3844778,node3285120x3844778,by simp⟩

theorem pass123032912 : sourceCheck [5,2,2,2,2,2,2,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x123032912]
  decide +kernel

theorem node32528x32762 : directEndpoint [5,4,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-462 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29968x32762 : directEndpoint [5,4,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1485 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node128272x131050 : directEndpoint [5,4,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (2772 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,1,1,1,1],825),([5,4,1,1,1,1,1,1],-462),([5,4,2,2,1,1],-1485)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32080x32762,node32528x32762,node29968x32762,by simp⟩

theorem node21776x32762 : directEndpoint [5,4,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-275 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87312x131050 : directEndpoint [5,4,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (1518 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2],308),([5,4,2,2,1,1],-1485),([5,4,2,2,2],-275)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21840x32762,node29968x32762,node21776x32762,by simp⟩

theorem node480528x524202 : directEndpoint [5,4,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-4136 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],154),([5,4,2,2,1,1,1,1],2772),([5,4,2,2,2,2],1518)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x131050,node128272x131050,node87312x131050,by simp⟩

theorem node3838224x4193620 : directEndpoint [5,4,4,3,2,2,1,1] [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (4136 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],-4136)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x524202,by simp⟩

theorem node27152x32762 : directEndpoint [5,5,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-275 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node27168x32762 : directEndpoint [6,4,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1485 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node108576x131050 : directEndpoint [6,6,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1518 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,1],-275),([6,4,2,2,1],-1485),([6,6,1,1,1],308)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27152x32762,node27168x32762,node30752x32762,by simp⟩

theorem node27264x32762 : directEndpoint [8,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-462 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node108672x131050 : directEndpoint [8,4,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-2772 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,1],-1485),([8,2,2,2,1],-462),([8,4,1,1,1],825)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27168x32762,node27264x32762,node30848x32762,by simp⟩

theorem node434304x524202 : directEndpoint [8,6,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-4136 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,1],-1518),([8,4,2,2,1],-2772),([8,6,1,1,1],-154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108576x131050,node108672x131050,node123008x131050,by simp⟩

theorem node3285120x4193620 : directEndpoint [8,6,4,3,1] [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (4136 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,1],-4136)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node434304x524202,by simp⟩

theorem node122822784x134195856 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-8272 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],4136),([8,6,4,3,1],4136)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4193620,node3285120x4193620,by simp⟩

theorem pass134195856 : sourceCheck [5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134195856]
  decide +kernel

theorem node7952x8170 : directEndpoint [5,4,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-63 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32528x32682 : directEndpoint [5,4,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (154 : ℤ) := by
  refine certified_endpoint [([5,2,1,1,1,1,1,1],91),([5,4,1,1,1,1],-63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8144x8170,node7952x8170,by simp⟩

theorem node5392x8170 : directEndpoint [5,4,2,2] [2,2,2,1,1,1,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29968x32682 : directEndpoint [5,4,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (171 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,1,1],120),([5,4,1,1,1,1],-63),([5,4,2,2],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7504x8170,node7952x8170,node5392x8170,by simp⟩

theorem node128272x130730 : directEndpoint [5,4,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-620 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,1,1,1,1],-295),([5,4,1,1,1,1,1,1],154),([5,4,2,2,1,1],171)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32080x32682,node32528x32682,node29968x32682,by simp⟩

theorem node7440x8170 : directEndpoint [5,4,2,1,1] [2,2,2,1,1,1,1,1,1,1] = (-90 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node21776x32682 : directEndpoint [5,4,2,2,2] [2,2,2,2,1,1,1,1,1,1,1] = (165 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],63),([5,4,2,1,1],-90),([5,4,2,2],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8170,node7440x8170,node5392x8170,by simp⟩

theorem node87312x130730 : directEndpoint [5,4,2,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2],-84),([5,4,2,2,1,1],171),([5,4,2,2,2],165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21840x32682,node29968x32682,node21776x32682,by simp⟩

theorem node480528x522922 : directEndpoint [5,4,2,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (1200 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],490),([5,4,2,2,1,1,1,1],-620),([5,4,2,2,2,2],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x130730,node128272x130730,node87312x130730,by simp⟩

theorem node3838224x4183380 : directEndpoint [5,4,4,3,2,2,1,1] [3,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-1200 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],1200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x522922,by simp⟩

theorem node6792x8170 : directEndpoint [4,4,2,2,1] [2,2,2,1,1,1,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node6800x8170 : directEndpoint [5,3,2,2,1] [2,2,2,1,1,1,1,1,1,1] = (90 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node27152x32682 : directEndpoint [5,5,2,2,1] [2,2,2,2,1,1,1,1,1,1,1] = (165 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1],-12),([5,3,2,2,1],90),([5,5,1,1,1],-63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6792x8170,node6800x8170,node7696x8170,by simp⟩

theorem node6816x8170 : directEndpoint [6,2,2,2,1] [2,2,2,1,1,1,1,1,1,1] = (63 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node27168x32682 : directEndpoint [6,4,2,2,1] [2,2,2,2,1,1,1,1,1,1,1] = (171 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1],-12),([6,2,2,2,1],63),([6,4,1,1,1],-120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6792x8170,node6816x8170,node7712x8170,by simp⟩

theorem node108576x130730 : directEndpoint [6,6,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,1],165),([6,4,2,2,1],171),([6,6,1,1,1],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27152x32682,node27168x32682,node30752x32682,by simp⟩

theorem node27264x32682 : directEndpoint [8,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1] = (154 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node108672x130730 : directEndpoint [8,4,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (620 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,1],171),([8,2,2,2,1],154),([8,4,1,1,1],-295)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27168x32682,node27264x32682,node30848x32682,by simp⟩

theorem node434304x522922 : directEndpoint [8,6,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (1200 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,1],90),([8,4,2,2,1],620),([8,6,1,1,1],-490)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108576x130730,node108672x130730,node123008x130730,by simp⟩

theorem node3285120x4183380 : directEndpoint [8,6,4,3,1] [3,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-1200 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,1],1200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node434304x522922,by simp⟩

theorem node122822784x133868176 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,2,2,2,2,2,2,1,1,1,1,1,1,1] = (2400 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-1200),([8,6,4,3,1],-1200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4183380,node3285120x4183380,by simp⟩

theorem pass133868176 : sourceCheck [5,3,2,2,2,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133868176]
  decide +kernel

#print axioms pass133868176
end
end KiwiLean.S0047.FiniteAtlas27
