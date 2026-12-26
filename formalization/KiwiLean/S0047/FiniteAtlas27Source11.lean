import KiwiLean.S0047.FiniteAtlas27Source10
namespace KiwiLean.S0047.FiniteAtlas27
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node64656x54564 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,3,2,2,2,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node42128x54564 : directEndpoint [5,3,3,3,2] [3,3,3,2,2,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x873032 : directEndpoint [5,3,3,3,2,2,1,1] [4,3,3,3,2,2,2,1] = (2 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],2),([5,3,3,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x54564,node42128x54564,by simp⟩

theorem node925824x873032 : directEndpoint [8,6,4,1,1] [4,3,3,3,2,2,2,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x111748160 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,3,3,3,2,2,2,1] = (4 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],2),([8,6,4,1,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x873032,node925824x873032,by simp⟩

theorem pass111748160 : sourceCheck [7,4,3,3,3,2,2,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x111748160]
  decide +kernel

theorem node64656x59684 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,3,3,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node42128x59684 : directEndpoint [5,3,3,3,2] [3,3,3,3,2,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x954952 : directEndpoint [5,3,3,3,2,2,1,1] [4,3,3,3,3,2,1,1] = (2 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],0),([5,3,3,3,2],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x59684,node42128x59684,by simp⟩

theorem node925824x954952 : directEndpoint [8,6,4,1,1] [4,3,3,3,3,2,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x122233920 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,3,3,3,3,2,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],2),([8,6,4,1,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x954952,node925824x954952,by simp⟩

theorem pass122233920 : sourceCheck [7,4,3,3,3,3,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x122233920]
  decide +kernel

theorem node959632x1047176 : directEndpoint [5,3,3,3,2,2,1,1] [4,4,2,2,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x1047176 : directEndpoint [8,6,4,1,1] [4,4,2,2,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134038592 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,4,2,2,1,1,1,1,1,1,1,1] = (-336 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-168),([8,6,4,1,1],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1047176,node925824x1047176,by simp⟩

theorem pass134038592 : sourceCheck [7,4,4,2,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134038592]
  decide +kernel

theorem node959632x1026696 : directEndpoint [5,3,3,3,2,2,1,1] [4,4,2,2,2,2,1,1,1,1] = (24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x1026696 : directEndpoint [8,6,4,1,1] [4,4,2,2,2,2,1,1,1,1] = (24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x131417152 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,4,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],24),([8,6,4,1,1],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1026696,node925824x1026696,by simp⟩

theorem pass131417152 : sourceCheck [7,4,4,2,2,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131417152]
  decide +kernel

theorem node959632x699016 : directEndpoint [5,3,3,3,2,2,1,1] [4,4,2,2,2,2,2,2] = (-40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x699016 : directEndpoint [8,6,4,1,1] [4,4,2,2,2,2,2,2] = (-40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x89474112 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,4,2,2,2,2,2,2] = (-80 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-40),([8,6,4,1,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x699016,node925824x699016,by simp⟩

theorem pass89474112 : sourceCheck [7,4,4,2,2,2,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89474112]
  decide +kernel

theorem node959632x1047688 : directEndpoint [5,3,3,3,2,2,1,1] [4,4,3,1,1,1,1,1,1,1,1,1] = (308 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x1047688 : directEndpoint [8,6,4,1,1] [4,4,3,1,1,1,1,1,1,1,1,1] = (308 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134104128 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,4,3,1,1,1,1,1,1,1,1,1] = (616 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],308),([8,6,4,1,1],308)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1047688,node925824x1047688,by simp⟩

theorem pass134104128 : sourceCheck [7,4,4,3,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134104128]
  decide +kernel

theorem node959632x1037448 : directEndpoint [5,3,3,3,2,2,1,1] [4,4,3,2,2,1,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x1037448 : directEndpoint [8,6,4,1,1] [4,4,3,2,2,1,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x132793408 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,4,3,2,2,1,1,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-12),([8,6,4,1,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1037448,node925824x1037448,by simp⟩

theorem pass132793408 : sourceCheck [7,4,4,3,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132793408]
  decide +kernel

theorem node959632x873608 : directEndpoint [5,3,3,3,2,2,1,1] [4,4,3,2,2,2,2,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x873608 : directEndpoint [8,6,4,1,1] [4,4,3,2,2,2,2,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x111821888 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,4,3,2,2,2,2,1] = (-24 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-12),([8,6,4,1,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x873608,node925824x873608,by simp⟩

theorem pass111821888 : sourceCheck [7,4,4,3,2,2,2,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x111821888]
  decide +kernel

theorem node959632x1041544 : directEndpoint [5,3,3,3,2,2,1,1] [4,4,3,3,1,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x1041544 : directEndpoint [8,6,4,1,1] [4,4,3,3,1,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x133317696 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,4,3,3,1,1,1,1,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],8),([8,6,4,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1041544,node925824x1041544,by simp⟩

theorem pass133317696 : sourceCheck [7,4,4,3,3,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133317696]
  decide +kernel

theorem node959632x992392 : directEndpoint [5,3,3,3,2,2,1,1] [4,4,3,3,3,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x992392 : directEndpoint [8,6,4,1,1] [4,4,3,3,3,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x127026240 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,4,3,3,3,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-4),([8,6,4,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x992392,node925824x992392,by simp⟩

theorem pass127026240 : sourceCheck [7,4,4,3,3,3,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x127026240]
  decide +kernel

theorem node959632x599176 : directEndpoint [5,3,3,3,2,2,1,1] [4,4,3,3,3,3] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x599176 : directEndpoint [8,6,4,1,1] [4,4,3,3,3,3] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x76694592 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,4,3,3,3,3] = (4 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],2),([8,6,4,1,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x599176,node925824x599176,by simp⟩

theorem pass76694592 : sourceCheck [7,4,4,3,3,3,3] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x76694592]
  decide +kernel

theorem node959632x1042568 : directEndpoint [5,3,3,3,2,2,1,1] [4,4,4,2,1,1,1,1,1,1] = (40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x1042568 : directEndpoint [8,6,4,1,1] [4,4,4,2,1,1,1,1,1,1] = (40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x133448768 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,4,4,2,1,1,1,1,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],40),([8,6,4,1,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1042568,node925824x1042568,by simp⟩

theorem pass133448768 : sourceCheck [7,4,4,4,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133448768]
  decide +kernel

theorem node959632x960648 : directEndpoint [5,3,3,3,2,2,1,1] [4,4,4,2,2,2,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x960648 : directEndpoint [8,6,4,1,1] [4,4,4,2,2,2,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x122963008 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,4,4,2,2,2,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],8),([8,6,4,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x960648,node925824x960648,by simp⟩

theorem pass122963008 : sourceCheck [7,4,4,4,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x122963008]
  decide +kernel

theorem node959632x1001608 : directEndpoint [5,3,3,3,2,2,1,1] [4,4,4,3,2,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x1001608 : directEndpoint [8,6,4,1,1] [4,4,4,3,2,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x128205888 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,4,4,3,2,1,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],4),([8,6,4,1,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1001608,node925824x1001608,by simp⟩

theorem pass128205888 : sourceCheck [7,4,4,4,3,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128205888]
  decide +kernel

theorem node959632x673928 : directEndpoint [5,3,3,3,2,2,1,1] [4,4,4,3,3,2] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x673928 : directEndpoint [8,6,4,1,1] [4,4,4,3,3,2] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x86262848 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,4,4,3,3,2] = (8 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],4),([8,6,4,1,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x673928,node925824x673928,by simp⟩

theorem pass86262848 : sourceCheck [7,4,4,4,3,3,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x86262848]
  decide +kernel

theorem node959632x1017992 : directEndpoint [5,3,3,3,2,2,1,1] [4,4,4,4,1,1,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x1017992 : directEndpoint [8,6,4,1,1] [4,4,4,4,1,1,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x130303040 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,4,4,4,1,1,1,1] = (-16 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-8),([8,6,4,1,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1017992,node925824x1017992,by simp⟩

theorem pass130303040 : sourceCheck [7,4,4,4,4,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x130303040]
  decide +kernel

theorem node959632x690312 : directEndpoint [5,3,3,3,2,2,1,1] [4,4,4,4,2,2] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x690312 : directEndpoint [8,6,4,1,1] [4,4,4,4,2,2] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x88360000 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,4,4,4,2,2] = (-16 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-8),([8,6,4,1,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x690312,node925824x690312,by simp⟩

theorem pass88360000 : sourceCheck [7,4,4,4,4,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x88360000]
  decide +kernel

theorem node959632x821384 : directEndpoint [5,3,3,3,2,2,1,1] [4,4,4,4,3,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x821384 : directEndpoint [8,6,4,1,1] [4,4,4,4,3,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x105137216 : directEndpoint [8,6,4,3,2,2,1,1] [7,4,4,4,4,3,1] = (8 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],4),([8,6,4,1,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x821384,node925824x821384,by simp⟩

theorem pass105137216 : sourceCheck [7,4,4,4,4,3,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x105137216]
  decide +kernel

theorem node25744x32762 : directEndpoint [5,3,3,3,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (220 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x1048400 : directEndpoint [5,3,3,3,2,2,1,1] [5,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-440 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],220),([5,3,3,3,1],220)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32762,node25744x32762,by simp⟩

theorem node28944x32762 : directEndpoint [5,4,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (220 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x1048400 : directEndpoint [8,6,4,1,1] [5,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-440 : ℤ) := by
  refine certified_endpoint [([5,4,4,1,1],220),([8,3,2,1,1],220)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node28944x32762,node29824x32762,by simp⟩

theorem node122822784x134195264 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-880 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-440),([8,6,4,1,1],-440)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048400,node925824x1048400,by simp⟩

theorem pass134195264 : sourceCheck [7,5,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134195264]
  decide +kernel

theorem node25744x32682 : directEndpoint [5,3,3,3,1] [2,2,2,2,1,1,1,1,1,1,1] = (-108 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1],-18),([5,3,2,2,1],90),([5,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6436x8170,node6800x8170,node7312x8170,by simp⟩

theorem node959632x1045840 : directEndpoint [5,3,3,3,2,2,1,1] [5,2,2,2,2,1,1,1,1,1,1,1] = (216 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-108),([5,3,3,3,1],-108)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32682,node25744x32682,by simp⟩

theorem node28944x32682 : directEndpoint [5,4,4,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-108 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],0),([5,4,2,1,1],-90),([5,4,4],18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8170,node7440x8170,node4368x8170,by simp⟩

theorem node925824x1045840 : directEndpoint [8,6,4,1,1] [5,2,2,2,2,1,1,1,1,1,1,1] = (216 : ℤ) := by
  refine certified_endpoint [([5,4,4,1,1],-108),([8,3,2,1,1],-108)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node28944x32682,node29824x32682,by simp⟩

theorem node122822784x133867584 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,2,2,2,2,1,1,1,1,1,1,1] = (432 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],216),([8,6,4,1,1],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1045840,node925824x1045840,by simp⟩

theorem pass133867584 : sourceCheck [7,5,2,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133867584]
  decide +kernel

theorem node6436x7850 : directEndpoint [3,3,3,3,1] [2,2,2,2,2,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node25744x31402 : directEndpoint [5,3,3,3,1] [2,2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1],-10),([5,3,2,2,1],10),([5,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6436x7850,node6800x7850,node7312x7850,by simp⟩

theorem node959632x1004880 : directEndpoint [5,3,3,3,2,2,1,1] [5,2,2,2,2,2,2,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-20),([5,3,3,3,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x31402,node25744x31402,by simp⟩

theorem node4368x7850 : directEndpoint [5,4,4] [2,2,2,2,2,1,1,1] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node28944x31402 : directEndpoint [5,4,4,1,1] [2,2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],0),([5,4,2,1,1],-10),([5,4,4],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x7850,node7440x7850,node4368x7850,by simp⟩

theorem node925824x1004880 : directEndpoint [8,6,4,1,1] [5,2,2,2,2,2,2,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([5,4,4,1,1],-20),([8,3,2,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node28944x31402,node29824x31402,by simp⟩

theorem node122822784x128624704 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,2,2,2,2,2,2,1,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],40),([8,6,4,1,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1004880,node925824x1004880,by simp⟩

theorem pass128624704 : sourceCheck [7,5,2,2,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128624704]
  decide +kernel

theorem node959632x1048464 : directEndpoint [5,3,3,3,2,2,1,1] [5,3,1,1,1,1,1,1,1,1,1,1,1,1] = (-3190 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x1048464 : directEndpoint [8,6,4,1,1] [5,3,1,1,1,1,1,1,1,1,1,1,1,1] = (-3190 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134203456 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,3,1,1,1,1,1,1,1,1,1,1,1,1] = (-6380 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-3190),([8,6,4,1,1],-3190)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048464,node925824x1048464,by simp⟩

theorem pass134203456 : sourceCheck [7,5,3,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134203456]
  decide +kernel

theorem node25744x32724 : directEndpoint [5,3,3,3,1] [3,2,2,1,1,1,1,1,1,1,1] = (76 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x1047184 : directEndpoint [5,3,3,3,2,2,1,1] [5,3,2,2,1,1,1,1,1,1,1,1] = (58 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-134),([5,3,3,3,1],76)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32724,node25744x32724,by simp⟩

theorem node925824x1047184 : directEndpoint [8,6,4,1,1] [5,3,2,2,1,1,1,1,1,1,1,1] = (58 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134039616 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,3,2,2,1,1,1,1,1,1,1,1] = (116 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],58),([8,6,4,1,1],58)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1047184,node925824x1047184,by simp⟩

theorem pass134039616 : sourceCheck [7,5,3,2,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134039616]
  decide +kernel

theorem node25744x32084 : directEndpoint [5,3,3,3,1] [3,2,2,2,2,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x1026704 : directEndpoint [5,3,3,3,2,2,1,1] [5,3,2,2,2,2,1,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-6),([5,3,3,3,1],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32084,node25744x32084,by simp⟩

theorem node925824x1026704 : directEndpoint [8,6,4,1,1] [5,3,2,2,2,2,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x131418176 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,3,2,2,2,2,1,1,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-6),([8,6,4,1,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1026704,node925824x1026704,by simp⟩

theorem pass131418176 : sourceCheck [7,5,3,2,2,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131418176]
  decide +kernel

theorem node25744x21844 : directEndpoint [5,3,3,3,1] [3,2,2,2,2,2,2] = (-20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x699024 : directEndpoint [5,3,3,3,2,2,1,1] [5,3,2,2,2,2,2,2] = (10 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],10),([5,3,3,3,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x21844,node25744x21844,by simp⟩

theorem node925824x699024 : directEndpoint [8,6,4,1,1] [5,3,2,2,2,2,2,2] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x89475136 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,3,2,2,2,2,2,2] = (20 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],10),([8,6,4,1,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x699024,node925824x699024,by simp⟩

theorem pass89475136 : sourceCheck [7,5,3,2,2,2,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89475136]
  decide +kernel

theorem node25744x32740 : directEndpoint [5,3,3,3,1] [3,3,1,1,1,1,1,1,1,1,1] = (62 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x1047696 : directEndpoint [5,3,3,3,2,2,1,1] [5,3,3,1,1,1,1,1,1,1,1,1] = (86 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-148),([5,3,3,3,1],62)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32740,node25744x32740,by simp⟩

theorem node925824x1047696 : directEndpoint [8,6,4,1,1] [5,3,3,1,1,1,1,1,1,1,1,1] = (86 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134105152 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,3,3,1,1,1,1,1,1,1,1,1] = (172 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],86),([8,6,4,1,1],86)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1047696,node925824x1047696,by simp⟩

theorem pass134105152 : sourceCheck [7,5,3,3,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134105152]
  decide +kernel

theorem node25744x32420 : directEndpoint [5,3,3,3,1] [3,3,2,2,1,1,1,1,1] = (-14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x1037456 : directEndpoint [5,3,3,3,2,2,1,1] [5,3,3,2,2,1,1,1,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],16),([5,3,3,3,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32420,node25744x32420,by simp⟩

theorem node925824x1037456 : directEndpoint [8,6,4,1,1] [5,3,3,2,2,1,1,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x132794432 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,3,3,2,2,1,1,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-2),([8,6,4,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1037456,node925824x1037456,by simp⟩

theorem pass132794432 : sourceCheck [7,5,3,3,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132794432]
  decide +kernel

theorem node32400x27300 : directEndpoint [5,3,2,1,1,1,1,1] [3,3,2,2,2,2,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node25744x27300 : directEndpoint [5,3,3,3,1] [3,3,2,2,2,2,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x873616 : directEndpoint [5,3,3,3,2,2,1,1] [5,3,3,2,2,2,2,1] = (6 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-12),([5,3,3,3,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x27300,node25744x27300,by simp⟩

theorem node925824x873616 : directEndpoint [8,6,4,1,1] [5,3,3,2,2,2,2,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x111822912 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,3,3,2,2,2,2,1] = (12 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],6),([8,6,4,1,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x873616,node925824x873616,by simp⟩

theorem pass111822912 : sourceCheck [7,5,3,3,2,2,2,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x111822912]
  decide +kernel

theorem node25744x32548 : directEndpoint [5,3,3,3,1] [3,3,3,1,1,1,1,1,1] = (20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x1041552 : directEndpoint [5,3,3,3,2,2,1,1] [5,3,3,3,1,1,1,1,1,1] = (5 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-25),([5,3,3,3,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32548,node25744x32548,by simp⟩

theorem node925824x1041552 : directEndpoint [8,6,4,1,1] [5,3,3,3,1,1,1,1,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x133318720 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,3,3,3,1,1,1,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],5),([8,6,4,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1041552,node925824x1041552,by simp⟩

theorem pass133318720 : sourceCheck [7,5,3,3,3,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133318720]
  decide +kernel

theorem node25744x29988 : directEndpoint [5,3,3,3,1] [3,3,3,2,2,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x959632 : directEndpoint [5,3,3,3,2,2,1,1] [5,3,3,3,2,2,1,1] = (1 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-5),([5,3,3,3,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x29988,node25744x29988,by simp⟩

theorem node925824x959632 : directEndpoint [8,6,4,1,1] [5,3,3,3,2,2,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x122832960 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,3,3,3,2,2,1,1] = (2 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],1),([8,6,4,1,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x959632,node925824x959632,by simp⟩

theorem pass122832960 : sourceCheck [7,5,3,3,3,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x122832960]
  decide +kernel

theorem node25744x31012 : directEndpoint [5,3,3,3,1] [3,3,3,3,1,1,1] = (14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x992400 : directEndpoint [5,3,3,3,2,2,1,1] [5,3,3,3,3,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-10),([5,3,3,3,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x31012,node25744x31012,by simp⟩

theorem node925824x992400 : directEndpoint [8,6,4,1,1] [5,3,3,3,3,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x127027264 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,3,3,3,3,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-4),([8,6,4,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x992400,node925824x992400,by simp⟩

theorem pass127027264 : sourceCheck [7,5,3,3,3,3,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x127027264]
  decide +kernel

theorem node25744x18724 : directEndpoint [5,3,3,3,1] [3,3,3,3,3] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x599184 : directEndpoint [5,3,3,3,2,2,1,1] [5,3,3,3,3,3] = (5 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],5),([5,3,3,3,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x18724,node25744x18724,by simp⟩

theorem node925824x599184 : directEndpoint [8,6,4,1,1] [5,3,3,3,3,3] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x76695616 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,3,3,3,3,3] = (10 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],5),([8,6,4,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x599184,node925824x599184,by simp⟩

theorem pass76695616 : sourceCheck [7,5,3,3,3,3,3] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x76695616]
  decide +kernel

theorem node25744x32744 : directEndpoint [5,3,3,3,1] [4,2,1,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x1047824 : directEndpoint [5,3,3,3,2,2,1,1] [5,4,2,1,1,1,1,1,1,1,1,1] = (224 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-112),([5,3,3,3,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32744,node25744x32744,by simp⟩

theorem node925824x1047824 : directEndpoint [8,6,4,1,1] [5,4,2,1,1,1,1,1,1,1,1,1] = (224 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134121536 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,4,2,1,1,1,1,1,1,1,1,1] = (448 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],224),([8,6,4,1,1],224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1047824,node925824x1047824,by simp⟩

theorem pass134121536 : sourceCheck [7,5,4,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134121536]
  decide +kernel

theorem node25744x32424 : directEndpoint [5,3,3,3,1] [4,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x1037584 : directEndpoint [5,3,3,3,2,2,1,1] [5,4,2,2,2,1,1,1,1,1] = (-16 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],8),([5,3,3,3,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32424,node25744x32424,by simp⟩

theorem node925824x1037584 : directEndpoint [8,6,4,1,1] [5,4,2,2,2,1,1,1,1,1] = (-16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x132810816 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,4,2,2,2,1,1,1,1,1] = (-32 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-16),([8,6,4,1,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1037584,node925824x1037584,by simp⟩

theorem pass132810816 : sourceCheck [7,5,4,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132810816]
  decide +kernel

theorem node25744x32584 : directEndpoint [5,3,3,3,1] [4,3,2,1,1,1,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x1042704 : directEndpoint [5,3,3,3,2,2,1,1] [5,4,3,2,1,1,1,1,1,1] = (-22 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],26),([5,3,3,3,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32584,node25744x32584,by simp⟩

theorem node925824x1042704 : directEndpoint [8,6,4,1,1] [5,4,3,2,1,1,1,1,1,1] = (-22 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x133466176 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,4,3,2,1,1,1,1,1,1] = (-44 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-22),([8,6,4,1,1],-22)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1042704,node925824x1042704,by simp⟩

theorem pass133466176 : sourceCheck [7,5,4,3,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133466176]
  decide +kernel

theorem node25744x30024 : directEndpoint [5,3,3,3,1] [4,3,2,2,2,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x960784 : directEndpoint [5,3,3,3,2,2,1,1] [5,4,3,2,2,2,1,1] = (2 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],2),([5,3,3,3,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x30024,node25744x30024,by simp⟩

theorem node925824x960784 : directEndpoint [8,6,4,1,1] [5,4,3,2,2,2,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x122980416 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,4,3,2,2,2,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],2),([8,6,4,1,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x960784,node925824x960784,by simp⟩

theorem pass122980416 : sourceCheck [7,5,4,3,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x122980416]
  decide +kernel

theorem node25744x31304 : directEndpoint [5,3,3,3,1] [4,3,3,2,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x1001744 : directEndpoint [5,3,3,3,2,2,1,1] [5,4,3,3,2,1,1,1] = (2 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],2),([5,3,3,3,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x31304,node25744x31304,by simp⟩

theorem node925824x1001744 : directEndpoint [8,6,4,1,1] [5,4,3,3,2,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x128223296 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,4,3,3,2,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],2),([8,6,4,1,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1001744,node925824x1001744,by simp⟩

theorem pass128223296 : sourceCheck [7,5,4,3,3,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128223296]
  decide +kernel

theorem node25744x21064 : directEndpoint [5,3,3,3,1] [4,3,3,3,2] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x674064 : directEndpoint [5,3,3,3,2,2,1,1] [5,4,3,3,3,2] = (-1 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],5),([5,3,3,3,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x21064,node25744x21064,by simp⟩

theorem node925824x674064 : directEndpoint [8,6,4,1,1] [5,4,3,3,3,2] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x86280256 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,4,3,3,3,2] = (-2 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-1),([8,6,4,1,1],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x674064,node925824x674064,by simp⟩

theorem pass86280256 : sourceCheck [7,5,4,3,3,3,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x86280256]
  decide +kernel

theorem node959632x1044752 : directEndpoint [5,3,3,3,2,2,1,1] [5,4,4,1,1,1,1,1,1,1] = (-56 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x1044752 : directEndpoint [8,6,4,1,1] [5,4,4,1,1,1,1,1,1,1] = (-56 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x133728320 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,4,4,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-56),([8,6,4,1,1],-56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1044752,node925824x1044752,by simp⟩

theorem pass133728320 : sourceCheck [7,5,4,4,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133728320]
  decide +kernel

theorem node959632x1003792 : directEndpoint [5,3,3,3,2,2,1,1] [5,4,4,2,2,1,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x1003792 : directEndpoint [8,6,4,1,1] [5,4,4,2,2,1,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x128485440 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,4,4,2,2,1,1,1] = (-16 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-8),([8,6,4,1,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1003792,node925824x1003792,by simp⟩

theorem pass128485440 : sourceCheck [7,5,4,4,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128485440]
  decide +kernel

theorem node959632x1020176 : directEndpoint [5,3,3,3,2,2,1,1] [5,4,4,3,1,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x1020176 : directEndpoint [8,6,4,1,1] [5,4,4,3,1,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x130582592 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,4,4,3,1,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-2),([8,6,4,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1020176,node925824x1020176,by simp⟩

theorem pass130582592 : sourceCheck [7,5,4,4,3,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x130582592]
  decide +kernel

theorem node959632x692496 : directEndpoint [5,3,3,3,2,2,1,1] [5,4,4,3,2,2] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x692496 : directEndpoint [8,6,4,1,1] [5,4,4,3,2,2] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x88639552 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,4,4,3,2,2] = (-4 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-2),([8,6,4,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x692496,node925824x692496,by simp⟩

theorem pass88639552 : sourceCheck [7,5,4,4,3,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x88639552]
  decide +kernel

theorem node959632x823568 : directEndpoint [5,3,3,3,2,2,1,1] [5,4,4,3,3,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node925824x823568 : directEndpoint [8,6,4,1,1] [5,4,4,3,3,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x105416768 : directEndpoint [8,6,4,3,2,2,1,1] [7,5,4,4,3,3,1] = (-4 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-2),([8,6,4,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x823568,node925824x823568,by simp⟩

theorem pass105416768 : sourceCheck [7,5,4,4,3,3,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x105416768]
  decide +kernel

theorem node959632x1048480 : directEndpoint [5,3,3,3,2,2,1,1] [6,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2728 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-407),([5,2,2,1,1,1,1,1],-3135)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16382,node16208x16382,by simp⟩

theorem node925824x1048480 : directEndpoint [8,6,4,1,1] [6,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2728 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134205504 : directEndpoint [8,6,4,3,2,2,1,1] [7,6,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-5456 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-2728),([8,6,4,1,1],-2728)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1048480,node925824x1048480,by simp⟩

theorem pass134205504 : sourceCheck [7,6,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134205504]
  decide +kernel

theorem node959632x1047200 : directEndpoint [5,3,3,3,2,2,1,1] [6,2,2,2,1,1,1,1,1,1,1,1] = (304 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-75),([5,2,2,1,1,1,1,1],229)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16362,node16208x16362,by simp⟩

theorem node925824x1047200 : directEndpoint [8,6,4,1,1] [6,2,2,2,1,1,1,1,1,1,1,1] = (304 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134041664 : directEndpoint [8,6,4,3,2,2,1,1] [7,6,2,2,2,1,1,1,1,1,1,1,1] = (608 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],304),([8,6,4,1,1],304)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1047200,node925824x1047200,by simp⟩

theorem pass134041664 : sourceCheck [7,6,2,2,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134041664]
  decide +kernel

theorem node959632x1026720 : directEndpoint [5,3,3,3,2,2,1,1] [6,2,2,2,2,2,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-15),([5,2,2,1,1,1,1,1],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16042,node16208x16042,by simp⟩

theorem node925824x1026720 : directEndpoint [8,6,4,1,1] [6,2,2,2,2,2,1,1,1,1] = (40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x131420224 : directEndpoint [8,6,4,3,2,2,1,1] [7,6,2,2,2,2,2,1,1,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],40),([8,6,4,1,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1026720,node925824x1026720,by simp⟩

theorem pass131420224 : sourceCheck [7,6,2,2,2,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131420224]
  decide +kernel

theorem node959632x1047840 : directEndpoint [5,3,3,3,2,2,1,1] [6,3,2,1,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-56),([5,2,2,1,1,1,1,1],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16372,node16208x16372,by simp⟩

theorem node925824x1047840 : directEndpoint [8,6,4,1,1] [6,3,2,1,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134123584 : directEndpoint [8,6,4,3,2,2,1,1] [7,6,3,2,1,1,1,1,1,1,1,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-28),([8,6,4,1,1],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1047840,node925824x1047840,by simp⟩

theorem pass134123584 : sourceCheck [7,6,3,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134123584]
  decide +kernel

theorem node959632x1037600 : directEndpoint [5,3,3,3,2,2,1,1] [6,3,2,2,2,1,1,1,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-12),([5,2,2,1,1,1,1,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16212,node16208x16212,by simp⟩

theorem node925824x1037600 : directEndpoint [8,6,4,1,1] [6,3,2,2,2,1,1,1,1,1] = (16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x132812864 : directEndpoint [8,6,4,3,2,2,1,1] [7,6,3,2,2,2,1,1,1,1,1] = (32 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],16),([8,6,4,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1037600,node925824x1037600,by simp⟩

theorem pass132812864 : sourceCheck [7,6,3,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132812864]
  decide +kernel

theorem node15018x13652 : directEndpoint [2,2,2,2,2,2,1,1] [3,2,2,2,2,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16208x13652 : directEndpoint [5,2,2,1,1,1,1,1] [3,2,2,2,2,2,1] = (-20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node959632x873760 : directEndpoint [5,3,3,3,2,2,1,1] [6,3,2,2,2,2,2,1] = (-20 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],0),([5,2,2,1,1,1,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x13652,node16208x13652,by simp⟩

theorem node925824x873760 : directEndpoint [8,6,4,1,1] [6,3,2,2,2,2,2,1] = (-20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x111841344 : directEndpoint [8,6,4,3,2,2,1,1] [7,6,3,2,2,2,2,2,1] = (-40 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-20),([8,6,4,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x873760,node925824x873760,by simp⟩

theorem pass111841344 : sourceCheck [7,6,3,2,2,2,2,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x111841344]
  decide +kernel

theorem node959632x1042720 : directEndpoint [5,3,3,3,2,2,1,1] [6,3,3,2,1,1,1,1,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-11),([5,2,2,1,1,1,1,1],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16292,node16208x16292,by simp⟩

theorem node925824x1042720 : directEndpoint [8,6,4,1,1] [6,3,3,2,1,1,1,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x133468224 : directEndpoint [8,6,4,3,2,2,1,1] [7,6,3,3,2,1,1,1,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-10),([8,6,4,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1042720,node925824x1042720,by simp⟩

theorem pass133468224 : sourceCheck [7,6,3,3,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133468224]
  decide +kernel

theorem node959632x960800 : directEndpoint [5,3,3,3,2,2,1,1] [6,3,3,2,2,2,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-3),([5,2,2,1,1,1,1,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15012,node16208x15012,by simp⟩

theorem node925824x960800 : directEndpoint [8,6,4,1,1] [6,3,3,2,2,2,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x122982464 : directEndpoint [8,6,4,3,2,2,1,1] [7,6,3,3,2,2,2,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-2),([8,6,4,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x960800,node925824x960800,by simp⟩

theorem pass122982464 : sourceCheck [7,6,3,3,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x122982464]
  decide +kernel

theorem node959632x1001760 : directEndpoint [5,3,3,3,2,2,1,1] [6,3,3,3,2,1,1,1] = (-1 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-2),([5,2,2,1,1,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15652,node16208x15652,by simp⟩

theorem node925824x1001760 : directEndpoint [8,6,4,1,1] [6,3,3,3,2,1,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x128225344 : directEndpoint [8,6,4,3,2,2,1,1] [7,6,3,3,3,2,1,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1,1],-1),([8,6,4,1,1],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node959632x1001760,node925824x1001760,by simp⟩

theorem pass128225344 : sourceCheck [7,6,3,3,3,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128225344]
  decide +kernel


def rows96 : List (List ℕ) := [[7,4,3,3,3,2,2,2,1],[7,4,3,3,3,3,1,1,1,1],[7,4,3,3,3,3,2,1,1],[7,4,3,3,3,3,2,2],[7,4,3,3,3,3,3,1],[7,4,4,1,1,1,1,1,1,1,1,1,1,1,1],[7,4,4,2,1,1,1,1,1,1,1,1,1,1],[7,4,4,2,2,1,1,1,1,1,1,1,1],[7,4,4,2,2,2,1,1,1,1,1,1],[7,4,4,2,2,2,2,1,1,1,1],[7,4,4,2,2,2,2,2,1,1],[7,4,4,2,2,2,2,2,2],[7,4,4,3,1,1,1,1,1,1,1,1,1],[7,4,4,3,2,1,1,1,1,1,1,1],[7,4,4,3,2,2,1,1,1,1,1],[7,4,4,3,2,2,2,1,1,1]]
theorem src96 : rows96.all sourceCheck = true := by
  simp only [rows96,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass111748160,by decide +kernel,pass122233920,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass134038592,by decide +kernel,pass131417152,by decide +kernel,pass89474112,pass134104128,by decide +kernel,pass132793408,by decide +kernel⟩
theorem norm96 : (rows96.map (sourceTerm 27 X)).sum = (64338591134691916922880000 : ℤ) := by decide +kernel
theorem pos96 : (rows96.map (finiteEnergyTerm 27 X true)).sum = (12237828805939346212777574400000 : ℤ) := by decide +kernel
theorem neg96 : (rows96.map (finiteEnergyTerm 27 X false)).sum = (15074438959303766632634204160000 : ℤ) := by decide +kernel

def rows97 : List (List ℕ) := [[7,4,4,3,2,2,2,2,1],[7,4,4,3,3,1,1,1,1,1,1],[7,4,4,3,3,2,1,1,1,1],[7,4,4,3,3,2,2,1,1],[7,4,4,3,3,2,2,2],[7,4,4,3,3,3,1,1,1],[7,4,4,3,3,3,2,1],[7,4,4,3,3,3,3],[7,4,4,4,1,1,1,1,1,1,1,1],[7,4,4,4,2,1,1,1,1,1,1],[7,4,4,4,2,2,1,1,1,1],[7,4,4,4,2,2,2,1,1],[7,4,4,4,2,2,2,2],[7,4,4,4,3,1,1,1,1,1],[7,4,4,4,3,2,1,1,1],[7,4,4,4,3,2,2,1]]
theorem src97 : rows97.all sourceCheck = true := by
  simp only [rows97,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass111821888,pass133317696,by decide +kernel,by decide +kernel,by decide +kernel,pass127026240,by decide +kernel,pass76694592,by decide +kernel,pass133448768,by decide +kernel,pass122963008,by decide +kernel,by decide +kernel,pass128205888,by decide +kernel⟩
theorem norm97 : (rows97.map (sourceTerm 27 X)).sum = (64874712719919745843200000 : ℤ) := by decide +kernel
theorem pos97 : (rows97.map (finiteEnergyTerm 27 X true)).sum = (3717843868850846245307596800000 : ℤ) := by decide +kernel
theorem neg97 : (rows97.map (finiteEnergyTerm 27 X false)).sum = (4748082633267227130407731200000 : ℤ) := by decide +kernel

def rows98 : List (List ℕ) := [[7,4,4,4,3,3,1,1],[7,4,4,4,3,3,2],[7,4,4,4,4,1,1,1,1],[7,4,4,4,4,2,1,1],[7,4,4,4,4,2,2],[7,4,4,4,4,3,1],[7,4,4,4,4,4],[7,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,5,2,2,1,1,1,1,1,1,1,1,1,1,1],[7,5,2,2,2,1,1,1,1,1,1,1,1,1],[7,5,2,2,2,2,1,1,1,1,1,1,1],[7,5,2,2,2,2,2,1,1,1,1,1],[7,5,2,2,2,2,2,2,1,1,1],[7,5,2,2,2,2,2,2,2,1],[7,5,3,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src98 : rows98.all sourceCheck = true := by
  simp only [rows98,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass86262848,pass130303040,by decide +kernel,pass88360000,pass105137216,by decide +kernel,by decide +kernel,by decide +kernel,pass134195264,by decide +kernel,pass133867584,by decide +kernel,pass128624704,by decide +kernel,pass134203456⟩
theorem norm98 : (rows98.map (sourceTerm 27 X)).sum = (108315802675192732139520000 : ℤ) := by decide +kernel
theorem pos98 : (rows98.map (finiteEnergyTerm 27 X true)).sum = (6115628469490729120666217344942080000 : ℤ) := by decide +kernel
theorem neg98 : (rows98.map (finiteEnergyTerm 27 X false)).sum = (6115750552521151828096945516462080000 : ℤ) := by decide +kernel

def rows99 : List (List ℕ) := [[7,5,3,2,1,1,1,1,1,1,1,1,1,1],[7,5,3,2,2,1,1,1,1,1,1,1,1],[7,5,3,2,2,2,1,1,1,1,1,1],[7,5,3,2,2,2,2,1,1,1,1],[7,5,3,2,2,2,2,2,1,1],[7,5,3,2,2,2,2,2,2],[7,5,3,3,1,1,1,1,1,1,1,1,1],[7,5,3,3,2,1,1,1,1,1,1,1],[7,5,3,3,2,2,1,1,1,1,1],[7,5,3,3,2,2,2,1,1,1],[7,5,3,3,2,2,2,2,1],[7,5,3,3,3,1,1,1,1,1,1],[7,5,3,3,3,2,1,1,1,1],[7,5,3,3,3,2,2,1,1],[7,5,3,3,3,2,2,2],[7,5,3,3,3,3,1,1,1]]
theorem src99 : rows99.all sourceCheck = true := by
  simp only [rows99,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass134039616,by decide +kernel,pass131418176,by decide +kernel,pass89475136,pass134105152,by decide +kernel,pass132794432,by decide +kernel,pass111822912,pass133318720,by decide +kernel,pass122832960,by decide +kernel,pass127027264⟩
theorem norm99 : (rows99.map (sourceTerm 27 X)).sum = (17479202145247748505600000 : ℤ) := by decide +kernel
theorem pos99 : (rows99.map (finiteEnergyTerm 27 X true)).sum = (1255795941586504834330214400000 : ℤ) := by decide +kernel
theorem neg99 : (rows99.map (finiteEnergyTerm 27 X false)).sum = (1424921477193634772475002880000 : ℤ) := by decide +kernel

def rows100 : List (List ℕ) := [[7,5,3,3,3,3,2,1],[7,5,3,3,3,3,3],[7,5,4,1,1,1,1,1,1,1,1,1,1,1],[7,5,4,2,1,1,1,1,1,1,1,1,1],[7,5,4,2,2,1,1,1,1,1,1,1],[7,5,4,2,2,2,1,1,1,1,1],[7,5,4,2,2,2,2,1,1,1],[7,5,4,2,2,2,2,2,1],[7,5,4,3,1,1,1,1,1,1,1,1],[7,5,4,3,2,1,1,1,1,1,1],[7,5,4,3,2,2,1,1,1,1],[7,5,4,3,2,2,2,1,1],[7,5,4,3,2,2,2,2],[7,5,4,3,3,1,1,1,1,1],[7,5,4,3,3,2,1,1,1],[7,5,4,3,3,2,2,1]]
theorem src100 : rows100.all sourceCheck = true := by
  simp only [rows100,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass76695616,by decide +kernel,pass134121536,by decide +kernel,pass132810816,by decide +kernel,by decide +kernel,by decide +kernel,pass133466176,by decide +kernel,pass122980416,by decide +kernel,by decide +kernel,pass128223296,by decide +kernel⟩
theorem norm100 : (rows100.map (sourceTerm 27 X)).sum = (81341113746805327134720000 : ℤ) := by decide +kernel
theorem pos100 : (rows100.map (finiteEnergyTerm 27 X true)).sum = (4406192428365012242633195520000 : ℤ) := by decide +kernel
theorem neg100 : (rows100.map (finiteEnergyTerm 27 X false)).sum = (4512446626733929349521735680000 : ℤ) := by decide +kernel

def rows101 : List (List ℕ) := [[7,5,4,3,3,3,1,1],[7,5,4,3,3,3,2],[7,5,4,4,1,1,1,1,1,1,1],[7,5,4,4,2,1,1,1,1,1],[7,5,4,4,2,2,1,1,1],[7,5,4,4,2,2,2,1],[7,5,4,4,3,1,1,1,1],[7,5,4,4,3,2,1,1],[7,5,4,4,3,2,2],[7,5,4,4,3,3,1],[7,5,4,4,4,1,1,1],[7,5,4,4,4,2,1],[7,5,4,4,4,3],[7,5,5,1,1,1,1,1,1,1,1,1,1],[7,5,5,2,1,1,1,1,1,1,1,1],[7,5,5,2,2,1,1,1,1,1,1]]
theorem src101 : rows101.all sourceCheck = true := by
  simp only [rows101,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass86280256,pass133728320,by decide +kernel,pass128485440,by decide +kernel,pass130582592,by decide +kernel,pass88639552,pass105416768,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm101 : (rows101.map (sourceTerm 27 X)).sum = (130713072553585887805440000 : ℤ) := by decide +kernel
theorem pos101 : (rows101.map (finiteEnergyTerm 27 X true)).sum = (90371490249134256877338624000000 : ℤ) := by decide +kernel
theorem neg101 : (rows101.map (finiteEnergyTerm 27 X false)).sum = (90502291222765492400821370880000 : ℤ) := by decide +kernel

def rows102 : List (List ℕ) := [[7,5,5,2,2,2,1,1,1,1],[7,5,5,2,2,2,2,1,1],[7,5,5,2,2,2,2,2],[7,5,5,3,1,1,1,1,1,1,1],[7,5,5,3,2,1,1,1,1,1],[7,5,5,3,2,2,1,1,1],[7,5,5,3,2,2,2,1],[7,5,5,3,3,1,1,1,1],[7,5,5,3,3,2,1,1],[7,5,5,3,3,2,2],[7,5,5,3,3,3,1],[7,5,5,4,1,1,1,1,1,1],[7,5,5,4,2,1,1,1,1],[7,5,5,4,2,2,1,1],[7,5,5,4,2,2,2],[7,5,5,4,3,1,1,1]]
theorem src102 : rows102.all sourceCheck = true := by decide +kernel
theorem norm102 : (rows102.map (sourceTerm 27 X)).sum = (48024605625994773135360000 : ℤ) := by decide +kernel
theorem pos102 : (rows102.map (finiteEnergyTerm 27 X true)).sum = (268549150224052396535316480000 : ℤ) := by decide +kernel
theorem neg102 : (rows102.map (finiteEnergyTerm 27 X false)).sum = (287263190890404046126448640000 : ℤ) := by decide +kernel

def rows103 : List (List ℕ) := [[7,5,5,4,3,2,1],[7,5,5,4,3,3],[7,5,5,4,4,1,1],[7,5,5,4,4,2],[7,5,5,5,1,1,1,1,1],[7,5,5,5,2,1,1,1],[7,5,5,5,2,2,1],[7,5,5,5,3,1,1],[7,5,5,5,3,2],[7,5,5,5,4,1],[7,5,5,5,5],[7,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,6,2,1,1,1,1,1,1,1,1,1,1,1,1],[7,6,2,2,1,1,1,1,1,1,1,1,1,1],[7,6,2,2,2,1,1,1,1,1,1,1,1],[7,6,2,2,2,2,1,1,1,1,1,1]]
theorem src103 : rows103.all sourceCheck = true := by
  simp only [rows103,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass134205504,by decide +kernel,pass134041664,by decide +kernel⟩
theorem norm103 : (rows103.map (sourceTerm 27 X)).sum = (109427483360979648184320000 : ℤ) := by decide +kernel
theorem pos103 : (rows103.map (finiteEnergyTerm 27 X true)).sum = (262913176804039926216511979520000 : ℤ) := by decide +kernel
theorem neg103 : (rows103.map (finiteEnergyTerm 27 X false)).sum = (255537441835017341737142845440000 : ℤ) := by decide +kernel

def rows104 : List (List ℕ) := [[7,6,2,2,2,2,2,1,1,1,1],[7,6,2,2,2,2,2,2,1,1],[7,6,2,2,2,2,2,2,2],[7,6,3,1,1,1,1,1,1,1,1,1,1,1],[7,6,3,2,1,1,1,1,1,1,1,1,1],[7,6,3,2,2,1,1,1,1,1,1,1],[7,6,3,2,2,2,1,1,1,1,1],[7,6,3,2,2,2,2,1,1,1],[7,6,3,2,2,2,2,2,1],[7,6,3,3,1,1,1,1,1,1,1,1],[7,6,3,3,2,1,1,1,1,1,1],[7,6,3,3,2,2,1,1,1,1],[7,6,3,3,2,2,2,1,1],[7,6,3,3,2,2,2,2],[7,6,3,3,3,1,1,1,1,1],[7,6,3,3,3,2,1,1,1]]
theorem src104 : rows104.all sourceCheck = true := by
  simp only [rows104,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass131420224,by decide +kernel,by decide +kernel,by decide +kernel,pass134123584,by decide +kernel,pass132812864,by decide +kernel,pass111841344,by decide +kernel,pass133468224,by decide +kernel,pass122982464,by decide +kernel,by decide +kernel,pass128225344⟩
theorem norm104 : (rows104.map (sourceTerm 27 X)).sum = (76684057588557619200000000 : ℤ) := by decide +kernel
theorem pos104 : (rows104.map (finiteEnergyTerm 27 X true)).sum = (8862113885467885826015232000000 : ℤ) := by decide +kernel
theorem neg104 : (rows104.map (finiteEnergyTerm 27 X false)).sum = (5822290627413940699987968000000 : ℤ) := by decide +kernel

#print axioms neg104
end
end KiwiLean.S0047.FiniteAtlas27
