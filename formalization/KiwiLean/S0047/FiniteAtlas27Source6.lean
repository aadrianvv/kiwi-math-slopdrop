import KiwiLean.S0047.FiniteAtlas27Tree22
namespace KiwiLean.S0047.FiniteAtlas27
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node120144x131070 : directEndpoint [5,2,2,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-70070 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node128272x131070 : directEndpoint [5,4,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-231660 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87312x131070 : directEndpoint [5,4,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-90090 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node480528x524282 : directEndpoint [5,4,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (251680 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1,1],-70070),([5,4,2,2,1,1,1,1],-231660),([5,4,2,2,2,2],-90090)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120144x131070,node128272x131070,node87312x131070,by simp⟩

theorem node3838224x4194260 : directEndpoint [5,4,4,3,2,2,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-251680 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],251680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x524282,by simp⟩

theorem node3285120x4194260 : directEndpoint [8,6,4,3,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-251680 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134216336 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (503360 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-251680),([8,6,4,3,1],-251680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4194260,node3285120x4194260,by simp⟩

theorem pass134216336 : sourceCheck [5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134216336]
  decide +kernel

theorem node480528x524244 : directEndpoint [5,4,2,2,2,2,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-6512 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],5456),([5,4,2,1,1,1,1,1],-1056)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65530,node64784x65530,by simp⟩

theorem node3838224x4193956 : directEndpoint [5,4,4,3,2,2,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (6512 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],-6512)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x524244,by simp⟩

theorem node3285120x4193956 : directEndpoint [8,6,4,3,1] [3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (6512 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134206608 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-13024 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],6512),([8,6,4,3,1],6512)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4193956,node3285120x4193956,by simp⟩

theorem pass134206608 : sourceCheck [5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134206608]
  decide +kernel

theorem node480528x523604 : directEndpoint [5,4,2,2,2,2,1,1] [3,2,2,2,2,1,1,1,1,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],384),([5,4,2,1,1,1,1,1],376)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65450,node64784x65450,by simp⟩

theorem node3838224x4188836 : directEndpoint [5,4,4,3,2,2,1,1] [3,3,2,2,2,2,1,1,1,1,1,1,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x523604,by simp⟩

theorem node434304x523604 : directEndpoint [8,6,2,2,1] [3,2,2,2,2,1,1,1,1,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,1],376),([8,6,2],384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54400x65450,node41088x65450,by simp⟩

theorem node3285120x4188836 : directEndpoint [8,6,4,3,1] [3,3,2,2,2,2,1,1,1,1,1,1,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node434304x523604,by simp⟩

theorem node122822784x134042768 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,3,2,2,2,2,1,1,1,1,1,1,1,1] = (-16 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],8),([8,6,4,3,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4188836,node3285120x4188836,by simp⟩

theorem pass134042768 : sourceCheck [5,3,3,2,2,2,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134042768]
  decide +kernel

theorem node480528x349524 : directEndpoint [5,4,2,2,2,2,1,1] [3,2,2,2,2,2,2,2,2] = (-280 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],224),([5,4,2,1,1,1,1,1],-56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x43690,node64784x43690,by simp⟩

theorem node3838224x2796196 : directEndpoint [5,4,4,3,2,2,1,1] [3,3,2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],-280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x349524,by simp⟩

theorem node434304x349524 : directEndpoint [8,6,2,2,1] [3,2,2,2,2,2,2,2,2] = (-280 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,1],-56),([8,6,2],224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54400x43690,node41088x43690,by simp⟩

theorem node3285120x2796196 : directEndpoint [8,6,4,3,1] [3,3,2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,1],-280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node434304x349524,by simp⟩

theorem node122822784x89478288 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,3,2,2,2,2,2,2,2,2] = (-560 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],280),([8,6,4,3,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x2796196,node3285120x2796196,by simp⟩

theorem pass89478288 : sourceCheck [5,3,3,2,2,2,2,2,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89478288]
  decide +kernel

theorem node480528x524260 : directEndpoint [5,4,2,2,2,2,1,1] [3,3,1,1,1,1,1,1,1,1,1,1,1,1,1] = (14586 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x4194084 : directEndpoint [5,4,4,3,2,2,1,1] [3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-14586 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],14586)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x524260,by simp⟩

theorem node3285120x4194084 : directEndpoint [8,6,4,3,1] [3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-14586 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134210704 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1] = (29172 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-14586),([8,6,4,3,1],-14586)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4194084,node3285120x4194084,by simp⟩

theorem pass134210704 : sourceCheck [5,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134210704]
  decide +kernel

theorem node60068x65492 : directEndpoint [3,3,2,2,2,2,1,1] [3,2,2,1,1,1,1,1,1,1,1,1] = (272 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],272)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x8186,by simp⟩

theorem node64784x65492 : directEndpoint [5,4,2,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1] = (-462 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],272),([5,4,2,1,1],-190)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x8186,node7440x8186,by simp⟩

theorem node480528x523940 : directEndpoint [5,4,2,2,2,2,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (-734 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],272),([5,4,2,1,1,1,1,1],-462)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65492,node64784x65492,by simp⟩

theorem node3838224x4191524 : directEndpoint [5,4,4,3,2,2,1,1] [3,3,3,2,2,1,1,1,1,1,1,1,1,1] = (734 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],-734)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x523940,by simp⟩

theorem node434304x523940 : directEndpoint [8,6,2,2,1] [3,3,2,2,1,1,1,1,1,1,1,1,1] = (-734 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4191524 : directEndpoint [8,6,4,3,1] [3,3,3,2,2,1,1,1,1,1,1,1,1,1] = (734 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,1],-734)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node434304x523940,by simp⟩

theorem node122822784x134128784 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,3,3,2,2,1,1,1,1,1,1,1,1,1] = (-1468 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],734),([8,6,4,3,1],734)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4191524,node3285120x4191524,by simp⟩

theorem pass134128784 : sourceCheck [5,3,3,3,2,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134128784]
  decide +kernel

theorem node60068x64852 : directEndpoint [3,3,2,2,2,2,1,1] [3,2,2,2,2,1,1,1,1,1] = (24 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x8106,by simp⟩

theorem node64784x64852 : directEndpoint [5,4,2,1,1,1,1,1] [3,2,2,2,2,1,1,1,1,1] = (-14 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],24),([5,4,2,1,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x8106,node7440x8106,by simp⟩

theorem node480528x518820 : directEndpoint [5,4,2,2,2,2,1,1] [3,3,2,2,2,2,1,1,1,1,1] = (-38 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],24),([5,4,2,1,1,1,1,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x64852,node64784x64852,by simp⟩

theorem node3838224x4150564 : directEndpoint [5,4,4,3,2,2,1,1] [3,3,3,2,2,2,2,1,1,1,1,1] = (38 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],-38)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x518820,by simp⟩

theorem node434304x518820 : directEndpoint [8,6,2,2,1] [3,3,2,2,2,2,1,1,1,1,1] = (-38 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4150564 : directEndpoint [8,6,4,3,1] [3,3,3,2,2,2,2,1,1,1,1,1] = (38 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,1],-38)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node434304x518820,by simp⟩

theorem node122822784x132818064 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,3,3,2,2,2,2,1,1,1,1,1] = (-76 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],38),([8,6,4,3,1],38)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4150564,node3285120x4150564,by simp⟩

theorem pass132818064 : sourceCheck [5,3,3,3,2,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132818064]
  decide +kernel

theorem node60068x54612 : directEndpoint [3,3,2,2,2,2,1,1] [3,2,2,2,2,2,2,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x6826,by simp⟩

theorem node64784x54612 : directEndpoint [5,4,2,1,1,1,1,1] [3,2,2,2,2,2,2,1] = (-30 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],0),([5,4,2,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x6826,node7440x6826,by simp⟩

theorem node480528x436900 : directEndpoint [5,4,2,2,2,2,1,1] [3,3,2,2,2,2,2,2,1] = (-30 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],0),([5,4,2,1,1,1,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x54612,node64784x54612,by simp⟩

theorem node3838224x3495204 : directEndpoint [5,4,4,3,2,2,1,1] [3,3,3,2,2,2,2,2,2,1] = (30 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x436900,by simp⟩

theorem node434304x436900 : directEndpoint [8,6,2,2,1] [3,3,2,2,2,2,2,2,1] = (-30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x3495204 : directEndpoint [8,6,4,3,1] [3,3,3,2,2,2,2,2,2,1] = (30 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node434304x436900,by simp⟩

theorem node122822784x111846544 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,3,3,2,2,2,2,2,2,1] = (-60 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],30),([8,6,4,3,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3495204,node3285120x3495204,by simp⟩

theorem pass111846544 : sourceCheck [5,3,3,3,2,2,2,2,2,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x111846544]
  decide +kernel

theorem node60068x65508 : directEndpoint [3,3,2,2,2,2,1,1] [3,3,1,1,1,1,1,1,1,1,1,1] = (414 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x65508 : directEndpoint [5,4,2,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1,1,1] = (-864 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node480528x524068 : directEndpoint [5,4,2,2,2,2,1,1] [3,3,3,1,1,1,1,1,1,1,1,1,1] = (-1278 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],414),([5,4,2,1,1,1,1,1],-864)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65508,node64784x65508,by simp⟩

theorem node3838224x4192548 : directEndpoint [5,4,4,3,2,2,1,1] [3,3,3,3,1,1,1,1,1,1,1,1,1,1] = (1278 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],-1278)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x524068,by simp⟩

theorem node3285120x4192548 : directEndpoint [8,6,4,3,1] [3,3,3,3,1,1,1,1,1,1,1,1,1,1] = (1278 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134161552 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,3,3,3,1,1,1,1,1,1,1,1,1,1] = (-2556 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],1278),([8,6,4,3,1],1278)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4192548,node3285120x4192548,by simp⟩

theorem pass134161552 : sourceCheck [5,3,3,3,3,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134161552]
  decide +kernel

theorem node60068x65188 : directEndpoint [3,3,2,2,2,2,1,1] [3,3,2,2,1,1,1,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x65188 : directEndpoint [5,4,2,1,1,1,1,1] [3,3,2,2,1,1,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node480528x521508 : directEndpoint [5,4,2,2,2,2,1,1] [3,3,3,2,2,1,1,1,1,1,1] = (-14 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],2),([5,4,2,1,1,1,1,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65188,node64784x65188,by simp⟩

theorem node3838224x4172068 : directEndpoint [5,4,4,3,2,2,1,1] [3,3,3,3,2,2,1,1,1,1,1,1] = (14 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x521508,by simp⟩

theorem node3285120x4172068 : directEndpoint [8,6,4,3,1] [3,3,3,3,2,2,1,1,1,1,1,1] = (14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x133506192 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,3,3,3,2,2,1,1,1,1,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],14),([8,6,4,3,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4172068,node3285120x4172068,by simp⟩

theorem pass133506192 : sourceCheck [5,3,3,3,3,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133506192]
  decide +kernel

theorem node60068x60068 : directEndpoint [3,3,2,2,2,2,1,1] [3,3,2,2,2,2,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x60068 : directEndpoint [5,4,2,1,1,1,1,1] [3,3,2,2,2,2,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node480528x480548 : directEndpoint [5,4,2,2,2,2,1,1] [3,3,3,2,2,2,2,1,1] = (-14 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],6),([5,4,2,1,1,1,1,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x60068,node64784x60068,by simp⟩

theorem node3838224x3844388 : directEndpoint [5,4,4,3,2,2,1,1] [3,3,3,3,2,2,2,2,1,1] = (14 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x480548,by simp⟩

theorem node3285120x3844388 : directEndpoint [8,6,4,3,1] [3,3,3,3,2,2,2,2,1,1] = (14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x123020432 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,3,3,3,2,2,2,2,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],14),([8,6,4,3,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3844388,node3285120x3844388,by simp⟩

theorem pass123020432 : sourceCheck [5,3,3,3,3,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x123020432]
  decide +kernel

theorem node60068x65316 : directEndpoint [3,3,2,2,2,2,1,1] [3,3,3,1,1,1,1,1,1,1] = (-30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x65316 : directEndpoint [5,4,2,1,1,1,1,1] [3,3,3,1,1,1,1,1,1,1] = (45 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node480528x522532 : directEndpoint [5,4,2,2,2,2,1,1] [3,3,3,3,1,1,1,1,1,1,1] = (75 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-30),([5,4,2,1,1,1,1,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65316,node64784x65316,by simp⟩

theorem node3838224x4180260 : directEndpoint [5,4,4,3,2,2,1,1] [3,3,3,3,3,1,1,1,1,1,1,1] = (-75 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x522532,by simp⟩

theorem node3285120x4180260 : directEndpoint [8,6,4,3,1] [3,3,3,3,3,1,1,1,1,1,1,1] = (-75 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x133768336 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,3,3,3,3,1,1,1,1,1,1,1] = (150 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-75),([8,6,4,3,1],-75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4180260,node3285120x4180260,by simp⟩

theorem pass133768336 : sourceCheck [5,3,3,3,3,3,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133768336]
  decide +kernel

theorem node60068x62756 : directEndpoint [3,3,2,2,2,2,1,1] [3,3,3,2,2,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x62756 : directEndpoint [5,4,2,1,1,1,1,1] [3,3,3,2,2,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node480528x502052 : directEndpoint [5,4,2,2,2,2,1,1] [3,3,3,3,2,2,1,1,1] = (-5 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],2),([5,4,2,1,1,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x62756,node64784x62756,by simp⟩

theorem node3838224x4016420 : directEndpoint [5,4,4,3,2,2,1,1] [3,3,3,3,3,2,2,1,1,1] = (5 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x502052,by simp⟩

theorem node3285120x4016420 : directEndpoint [8,6,4,3,1] [3,3,3,3,3,2,2,1,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x128525456 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,3,3,3,3,2,2,1,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],5),([8,6,4,3,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4016420,node3285120x4016420,by simp⟩

theorem pass128525456 : sourceCheck [5,3,3,3,3,3,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128525456]
  decide +kernel

theorem node60068x63780 : directEndpoint [3,3,2,2,2,2,1,1] [3,3,3,3,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x63780 : directEndpoint [5,4,2,1,1,1,1,1] [3,3,3,3,1,1,1,1] = (9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node480528x510244 : directEndpoint [5,4,2,2,2,2,1,1] [3,3,3,3,3,1,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-6),([5,4,2,1,1,1,1,1],9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x63780,node64784x63780,by simp⟩

theorem node3838224x4081956 : directEndpoint [5,4,4,3,2,2,1,1] [3,3,3,3,3,3,1,1,1,1] = (-15 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x510244,by simp⟩

theorem node3285120x4081956 : directEndpoint [8,6,4,3,1] [3,3,3,3,3,3,1,1,1,1] = (-15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x130622608 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,3,3,3,3,3,1,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-15),([8,6,4,3,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4081956,node3285120x4081956,by simp⟩

theorem pass130622608 : sourceCheck [5,3,3,3,3,3,3,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x130622608]
  decide +kernel

theorem node60068x43300 : directEndpoint [3,3,2,2,2,2,1,1] [3,3,3,3,2,2] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x43300 : directEndpoint [5,4,2,1,1,1,1,1] [3,3,3,3,2,2] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node480528x346404 : directEndpoint [5,4,2,2,2,2,1,1] [3,3,3,3,3,2,2] = (-5 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],2),([5,4,2,1,1,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x43300,node64784x43300,by simp⟩

theorem node3838224x2771236 : directEndpoint [5,4,4,3,2,2,1,1] [3,3,3,3,3,3,2,2] = (5 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480528x346404,by simp⟩

theorem node3285120x2771236 : directEndpoint [8,6,4,3,1] [3,3,3,3,3,3,2,2] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x88679568 : directEndpoint [8,6,4,3,2,2,1,1] [5,3,3,3,3,3,3,2,2] = (-10 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],5),([8,6,4,3,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x2771236,node3285120x2771236,by simp⟩

theorem pass88679568 : sourceCheck [5,3,3,3,3,3,3,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x88679568]
  decide +kernel

theorem node239908x262142 : directEndpoint [3,3,3,3,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-180180 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x262142 : directEndpoint [5,4,4,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-280280 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node168208x262142 : directEndpoint [5,4,4,3,2] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-100100 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x4194280 : directEndpoint [5,4,4,3,2,2,1,1] [4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1161160 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-180180),([5,3,2,2,2,2,1,1],-600600),([5,4,4,1,1,1,1,1],-280280),([5,4,4,3,2],-100100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x262142,node240272x262142,node258320x262142,node168208x262142,by simp⟩

theorem node3285120x4194280 : directEndpoint [8,6,4,3,1] [4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-1161160 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134216976 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (2322320 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-1161160),([8,6,4,3,1],-1161160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4194280,node3285120x4194280,by simp⟩

theorem pass134216976 : sourceCheck [5,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134216976]
  decide +kernel

theorem node239908x262132 : directEndpoint [3,3,3,3,2,2,1,1] [3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-3861 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x262132 : directEndpoint [5,3,2,2,2,2,1,1] [3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-17160 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32528x32766 : directEndpoint [5,4,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-6006 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node28944x32766 : directEndpoint [5,4,4,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (2860 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x262132 : directEndpoint [5,4,4,1,1,1,1,1] [3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (14014 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-17160),([5,4,1,1,1,1,1,1],-6006),([5,4,4,1,1],2860)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32766,node32528x32766,node28944x32766,by simp⟩

theorem node168208x262132 : directEndpoint [5,4,4,3,2] [3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (715 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x4194120 : directEndpoint [5,4,4,3,2,2,1,1] [4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-6292 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-3861),([5,3,2,2,2,2,1,1],-17160),([5,4,4,1,1,1,1,1],14014),([5,4,4,3,2],715)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x262132,node240272x262132,node258320x262132,node168208x262132,by simp⟩

theorem node205328x262132 : directEndpoint [5,5,4,3,1] [3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-715 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x262132 : directEndpoint [8,3,3,3,1] [3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-14014 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x262132 : directEndpoint [8,6,2,1,1] [3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (17160 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x262132 : directEndpoint [8,6,4] [3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (3861 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4194120 : directEndpoint [8,6,4,3,1] [4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-6292 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-715),([8,3,3,3,1],-14014),([8,6,2,1,1],17160),([8,6,4],3861)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x262132,node205952x262132,node237696x262132,node139392x262132,by simp⟩

theorem node122822784x134211856 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (12584 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-6292),([8,6,4,3,1],-6292)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4194120,node3285120x4194120,by simp⟩

theorem pass134211856 : sourceCheck [5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134211856]
  decide +kernel

theorem node239908x262052 : directEndpoint [3,3,3,3,2,2,1,1] [3,3,2,1,1,1,1,1,1,1,1,1,1] = (-351 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x262052 : directEndpoint [5,3,2,2,2,2,1,1] [3,3,2,1,1,1,1,1,1,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32756,by simp⟩

theorem node3856x4094 : directEndpoint [5,4,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (160 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32528x32756 : directEndpoint [5,4,1,1,1,1,1,1] [3,2,1,1,1,1,1,1,1,1,1,1] = (294 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],-224),([5,1,1,1,1,1,1,1],-90),([5,4,1,1,1],160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x4094,node4080x4094,node3856x4094,by simp⟩

theorem node28944x32756 : directEndpoint [5,4,4,1,1] [3,2,1,1,1,1,1,1,1,1,1,1] = (160 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x262052 : directEndpoint [5,4,4,1,1,1,1,1] [3,3,2,1,1,1,1,1,1,1,1,1,1] = (364 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],90),([5,4,1,1,1,1,1,1],294),([5,4,4,1,1],160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32756,node32528x32756,node28944x32756,by simp⟩

theorem node21776x32756 : directEndpoint [5,4,2,2,2] [3,2,1,1,1,1,1,1,1,1,1,1] = (-125 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node168208x262052 : directEndpoint [5,4,4,3,2] [3,3,2,1,1,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],-125),([5,4,4,1,1],160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x32756,node28944x32756,by simp⟩

theorem node3838224x4192840 : directEndpoint [5,4,4,3,2,2,1,1] [4,3,3,2,1,1,1,1,1,1,1,1,1,1] = (68 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-351),([5,3,2,2,2,2,1,1],90),([5,4,4,1,1,1,1,1],364),([5,4,4,3,2],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x262052,node240272x262052,node258320x262052,node168208x262052,by simp⟩

theorem node25744x32756 : directEndpoint [5,3,3,3,1] [3,2,1,1,1,1,1,1,1,1,1,1] = (-160 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node27152x32756 : directEndpoint [5,5,2,2,1] [3,2,1,1,1,1,1,1,1,1,1,1] = (125 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205328x262052 : directEndpoint [5,5,4,3,1] [3,3,2,1,1,1,1,1,1,1,1,1,1] = (35 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],-160),([5,5,2,2,1],125)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32756,node27152x32756,by simp⟩

theorem node27264x32756 : directEndpoint [8,2,2,2,1] [3,2,1,1,1,1,1,1,1,1,1,1] = (-294 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x262052 : directEndpoint [8,3,3,3,1] [3,3,2,1,1,1,1,1,1,1,1,1,1] = (-364 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],-160),([8,2,2,2,1],-294),([8,3,2,1,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32756,node27264x32756,node29824x32756,by simp⟩

theorem node237696x262052 : directEndpoint [8,6,2,1,1] [3,3,2,1,1,1,1,1,1,1,1,1,1] = (-90 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x262052 : directEndpoint [8,6,4] [3,3,2,1,1,1,1,1,1,1,1,1,1] = (351 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4192840 : directEndpoint [8,6,4,3,1] [4,3,3,2,1,1,1,1,1,1,1,1,1,1] = (68 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],35),([8,3,3,3,1],-364),([8,6,2,1,1],-90),([8,6,4],351)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x262052,node205952x262052,node237696x262052,node139392x262052,by simp⟩

theorem node122822784x134170896 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,3,3,2,1,1,1,1,1,1,1,1,1,1] = (-136 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],68),([8,6,4,3,1],68)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4192840,node3285120x4192840,by simp⟩

theorem pass134170896 : sourceCheck [5,4,3,3,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134170896]
  decide +kernel

theorem node239908x260772 : directEndpoint [3,3,3,3,2,2,1,1] [3,3,2,2,2,1,1,1,1,1,1] = (-27 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x260772 : directEndpoint [5,3,2,2,2,2,1,1] [3,3,2,2,2,1,1,1,1,1,1] = (-22 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-22)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32596,by simp⟩

theorem node3856x4074 : directEndpoint [5,4,1,1,1] [2,2,2,1,1,1,1,1,1] = (-48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32528x32596 : directEndpoint [5,4,1,1,1,1,1,1] [3,2,2,2,1,1,1,1,1,1] = (-18 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],-8),([5,1,1,1,1,1,1,1],22),([5,4,1,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x4074,node4080x4074,node3856x4074,by simp⟩

theorem node28944x32596 : directEndpoint [5,4,4,1,1] [3,2,2,2,1,1,1,1,1,1] = (-48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x260772 : directEndpoint [5,4,4,1,1,1,1,1] [3,3,2,2,2,1,1,1,1,1,1] = (-44 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-22),([5,4,1,1,1,1,1,1],-18),([5,4,4,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32596,node32528x32596,node28944x32596,by simp⟩

theorem node21776x32596 : directEndpoint [5,4,2,2,2] [3,2,2,2,1,1,1,1,1,1] = (-25 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node168208x260772 : directEndpoint [5,4,4,3,2] [3,3,2,2,2,1,1,1,1,1,1] = (73 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],-25),([5,4,4,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x32596,node28944x32596,by simp⟩

theorem node3838224x4172360 : directEndpoint [5,4,4,3,2,2,1,1] [4,3,3,2,2,2,1,1,1,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-27),([5,3,2,2,2,2,1,1],-22),([5,4,4,1,1,1,1,1],-44),([5,4,4,3,2],73)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x260772,node240272x260772,node258320x260772,node168208x260772,by simp⟩

theorem node25744x32596 : directEndpoint [5,3,3,3,1] [3,2,2,2,1,1,1,1,1,1] = (48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node27152x32596 : directEndpoint [5,5,2,2,1] [3,2,2,2,1,1,1,1,1,1] = (25 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205328x260772 : directEndpoint [5,5,4,3,1] [3,3,2,2,2,1,1,1,1,1,1] = (-73 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],48),([5,5,2,2,1],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32596,node27152x32596,by simp⟩

theorem node27264x32596 : directEndpoint [8,2,2,2,1] [3,2,2,2,1,1,1,1,1,1] = (18 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x260772 : directEndpoint [8,3,3,3,1] [3,3,2,2,2,1,1,1,1,1,1] = (44 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],48),([8,2,2,2,1],18),([8,3,2,1,1],22)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32596,node27264x32596,node29824x32596,by simp⟩

theorem node237696x260772 : directEndpoint [8,6,2,1,1] [3,3,2,2,2,1,1,1,1,1,1] = (22 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x260772 : directEndpoint [8,6,4] [3,3,2,2,2,1,1,1,1,1,1] = (27 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4172360 : directEndpoint [8,6,4,3,1] [4,3,3,2,2,2,1,1,1,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-73),([8,3,3,3,1],44),([8,6,2,1,1],22),([8,6,4],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x260772,node205952x260772,node237696x260772,node139392x260772,by simp⟩

theorem node122822784x133515536 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,3,3,2,2,2,1,1,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-20),([8,6,4,3,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4172360,node3285120x4172360,by simp⟩

theorem pass133515536 : sourceCheck [5,4,3,3,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133515536]
  decide +kernel

theorem node239908x240292 : directEndpoint [3,3,3,3,2,2,1,1] [3,3,2,2,2,2,2,1,1] = (9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x240292 : directEndpoint [5,3,2,2,2,2,1,1] [3,3,2,2,2,2,2,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x30036,by simp⟩

theorem node3856x3754 : directEndpoint [5,4,1,1,1] [2,2,2,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32528x30036 : directEndpoint [5,4,1,1,1,1,1,1] [3,2,2,2,2,2,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],-16),([5,1,1,1,1,1,1,1],-10),([5,4,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x3754,node4080x3754,node3856x3754,by simp⟩

theorem node28944x30036 : directEndpoint [5,4,4,1,1] [3,2,2,2,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x240292 : directEndpoint [5,4,4,1,1,1,1,1] [3,3,2,2,2,2,2,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],10),([5,4,1,1,1,1,1,1],6),([5,4,4,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x30036,node32528x30036,node28944x30036,by simp⟩

theorem node21776x30036 : directEndpoint [5,4,2,2,2] [3,2,2,2,2,2,1,1] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node168208x240292 : directEndpoint [5,4,4,3,2] [3,3,2,2,2,2,2,1,1] = (5 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],-5),([5,4,4,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x30036,node28944x30036,by simp⟩

theorem node3838224x3844680 : directEndpoint [5,4,4,3,2,2,1,1] [4,3,3,2,2,2,2,2,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],9),([5,3,2,2,2,2,1,1],10),([5,4,4,1,1,1,1,1],-4),([5,4,4,3,2],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x240292,node240272x240292,node258320x240292,node168208x240292,by simp⟩

theorem node25744x30036 : directEndpoint [5,3,3,3,1] [3,2,2,2,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node27152x30036 : directEndpoint [5,5,2,2,1] [3,2,2,2,2,2,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205328x240292 : directEndpoint [5,5,4,3,1] [3,3,2,2,2,2,2,1,1] = (-5 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],0),([5,5,2,2,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x30036,node27152x30036,by simp⟩

theorem node27264x30036 : directEndpoint [8,2,2,2,1] [3,2,2,2,2,2,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x240292 : directEndpoint [8,3,3,3,1] [3,3,2,2,2,2,2,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],0),([8,2,2,2,1],-6),([8,3,2,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x30036,node27264x30036,node29824x30036,by simp⟩

theorem node237696x240292 : directEndpoint [8,6,2,1,1] [3,3,2,2,2,2,2,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x240292 : directEndpoint [8,6,4] [3,3,2,2,2,2,2,1,1] = (-9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x3844680 : directEndpoint [8,6,4,3,1] [4,3,3,2,2,2,2,2,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-5),([8,3,3,3,1],4),([8,6,2,1,1],-10),([8,6,4],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x240292,node205952x240292,node237696x240292,node139392x240292,by simp⟩

theorem node122822784x123029776 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,3,3,2,2,2,2,2,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],20),([8,6,4,3,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3844680,node3285120x3844680,by simp⟩

theorem pass123029776 : sourceCheck [5,4,3,3,2,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x123029776]
  decide +kernel

theorem node239908x261412 : directEndpoint [3,3,3,3,2,2,1,1] [3,3,3,2,1,1,1,1,1,1,1] = (-36 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x261412 : directEndpoint [5,3,2,2,2,2,1,1] [3,3,3,2,1,1,1,1,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32400x32676 : directEndpoint [5,3,2,1,1,1,1,1] [3,3,2,1,1,1,1,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4068x4084 : directEndpoint [3,3,1,1,1,1,1,1] [3,2,1,1,1,1,1,1,1] = (-14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4080x4084 : directEndpoint [5,1,1,1,1,1,1,1] [3,2,1,1,1,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3856x4084 : directEndpoint [5,4,1,1,1] [3,2,1,1,1,1,1,1,1] = (34 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32528x32676 : directEndpoint [5,4,1,1,1,1,1,1] [3,3,2,1,1,1,1,1,1,1] = (42 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],-14),([5,1,1,1,1,1,1,1],-6),([5,4,1,1,1],34)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x4084,node4080x4084,node3856x4084,by simp⟩

theorem node28944x32676 : directEndpoint [5,4,4,1,1] [3,3,2,1,1,1,1,1,1,1] = (34 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x261412 : directEndpoint [5,4,4,1,1,1,1,1] [3,3,3,2,1,1,1,1,1,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],6),([5,4,1,1,1,1,1,1],42),([5,4,4,1,1],34)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32676,node32528x32676,node28944x32676,by simp⟩

theorem node21776x32676 : directEndpoint [5,4,2,2,2] [3,3,2,1,1,1,1,1,1,1] = (40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node168208x261412 : directEndpoint [5,4,4,3,2] [3,3,3,2,1,1,1,1,1,1,1] = (-74 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],40),([5,4,4,1,1],34)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x32676,node28944x32676,by simp⟩

theorem node3838224x4182600 : directEndpoint [5,4,4,3,2,2,1,1] [4,3,3,3,2,1,1,1,1,1,1,1] = (-34 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-36),([5,3,2,2,2,2,1,1],6),([5,4,4,1,1,1,1,1],70),([5,4,4,3,2],-74)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x261412,node240272x261412,node258320x261412,node168208x261412,by simp⟩

theorem node25744x32676 : directEndpoint [5,3,3,3,1] [3,3,2,1,1,1,1,1,1,1] = (-34 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node27152x32676 : directEndpoint [5,5,2,2,1] [3,3,2,1,1,1,1,1,1,1] = (-40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205328x261412 : directEndpoint [5,5,4,3,1] [3,3,3,2,1,1,1,1,1,1,1] = (74 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],-34),([5,5,2,2,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32676,node27152x32676,by simp⟩

theorem node27264x32676 : directEndpoint [8,2,2,2,1] [3,3,2,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x32676 : directEndpoint [8,3,2,1,1] [3,3,2,1,1,1,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x261412 : directEndpoint [8,3,3,3,1] [3,3,3,2,1,1,1,1,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],-34),([8,2,2,2,1],-42),([8,3,2,1,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32676,node27264x32676,node29824x32676,by simp⟩

theorem node237696x261412 : directEndpoint [8,6,2,1,1] [3,3,3,2,1,1,1,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x261412 : directEndpoint [8,6,4] [3,3,3,2,1,1,1,1,1,1,1] = (36 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4182600 : directEndpoint [8,6,4,3,1] [4,3,3,3,2,1,1,1,1,1,1,1] = (-34 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],74),([8,3,3,3,1],-70),([8,6,2,1,1],-6),([8,6,4],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x261412,node205952x261412,node237696x261412,node139392x261412,by simp⟩

theorem node122822784x133843216 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,3,3,3,2,1,1,1,1,1,1,1] = (68 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-34),([8,6,4,3,1],-34)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4182600,node3285120x4182600,by simp⟩

theorem pass133843216 : sourceCheck [5,4,3,3,3,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133843216]
  decide +kernel

theorem node239908x251172 : directEndpoint [3,3,3,3,2,2,1,1] [3,3,3,2,2,2,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x251172 : directEndpoint [5,3,2,2,2,2,1,1] [3,3,3,2,2,2,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32400x31396 : directEndpoint [5,3,2,1,1,1,1,1] [3,3,2,2,2,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4068x3924 : directEndpoint [3,3,1,1,1,1,1,1] [3,2,2,2,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4080x3924 : directEndpoint [5,1,1,1,1,1,1,1] [3,2,2,2,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3856x3924 : directEndpoint [5,4,1,1,1] [3,2,2,2,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32528x31396 : directEndpoint [5,4,1,1,1,1,1,1] [3,3,2,2,2,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],-2),([5,1,1,1,1,1,1,1],-2),([5,4,1,1,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x3924,node4080x3924,node3856x3924,by simp⟩

theorem node28944x31396 : directEndpoint [5,4,4,1,1] [3,3,2,2,2,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x251172 : directEndpoint [5,4,4,1,1,1,1,1] [3,3,3,2,2,2,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],2),([5,4,1,1,1,1,1,1],6),([5,4,4,1,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x31396,node32528x31396,node28944x31396,by simp⟩

theorem node21776x31396 : directEndpoint [5,4,2,2,2] [3,3,2,2,2,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node168208x251172 : directEndpoint [5,4,4,3,2] [3,3,3,2,2,2,1,1,1] = (-14 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],8),([5,4,4,1,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x31396,node28944x31396,by simp⟩

theorem node3838224x4018760 : directEndpoint [5,4,4,3,2,2,1,1] [4,3,3,3,2,2,2,1,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],0),([5,3,2,2,2,2,1,1],2),([5,4,4,1,1,1,1,1],10),([5,4,4,3,2],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x251172,node240272x251172,node258320x251172,node168208x251172,by simp⟩

theorem node25744x31396 : directEndpoint [5,3,3,3,1] [3,3,2,2,2,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node27152x31396 : directEndpoint [5,5,2,2,1] [3,3,2,2,2,1,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205328x251172 : directEndpoint [5,5,4,3,1] [3,3,3,2,2,2,1,1,1] = (14 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],-6),([5,5,2,2,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x31396,node27152x31396,by simp⟩

theorem node27264x31396 : directEndpoint [8,2,2,2,1] [3,3,2,2,2,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x31396 : directEndpoint [8,3,2,1,1] [3,3,2,2,2,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x251172 : directEndpoint [8,3,3,3,1] [3,3,3,2,2,2,1,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],-6),([8,2,2,2,1],-6),([8,3,2,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x31396,node27264x31396,node29824x31396,by simp⟩

theorem node237696x251172 : directEndpoint [8,6,2,1,1] [3,3,3,2,2,2,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x251172 : directEndpoint [8,6,4] [3,3,3,2,2,2,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4018760 : directEndpoint [8,6,4,3,1] [4,3,3,3,2,2,2,1,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],14),([8,3,3,3,1],-10),([8,6,2,1,1],-2),([8,6,4],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x251172,node205952x251172,node237696x251172,node139392x251172,by simp⟩

theorem node122822784x128600336 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,3,3,3,2,2,2,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-2),([8,6,4,3,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4018760,node3285120x4018760,by simp⟩

theorem pass128600336 : sourceCheck [5,4,3,3,3,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128600336]
  decide +kernel

theorem node239908x256292 : directEndpoint [3,3,3,3,2,2,1,1] [3,3,3,3,2,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x256292 : directEndpoint [5,3,2,2,2,2,1,1] [3,3,3,3,2,1,1,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32400x32036 : directEndpoint [5,3,2,1,1,1,1,1] [3,3,3,2,1,1,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4068x4004 : directEndpoint [3,3,1,1,1,1,1,1] [3,3,2,1,1,1,1] = (7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4080x4004 : directEndpoint [5,1,1,1,1,1,1,1] [3,3,2,1,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3856x4004 : directEndpoint [5,4,1,1,1] [3,3,2,1,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32528x32036 : directEndpoint [5,4,1,1,1,1,1,1] [3,3,3,2,1,1,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],7),([5,1,1,1,1,1,1,1],-3),([5,4,1,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x4004,node4080x4004,node3856x4004,by simp⟩

theorem node28944x32036 : directEndpoint [5,4,4,1,1] [3,3,3,2,1,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x256292 : directEndpoint [5,4,4,1,1,1,1,1] [3,3,3,3,2,1,1,1,1] = (-17 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],3),([5,4,1,1,1,1,1,1],-12),([5,4,4,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32036,node32528x32036,node28944x32036,by simp⟩

theorem node21776x32036 : directEndpoint [5,4,2,2,2] [3,3,3,2,1,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node168208x256292 : directEndpoint [5,4,4,3,2] [3,3,3,3,2,1,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],-2),([5,4,4,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x32036,node28944x32036,by simp⟩

theorem node3838224x4100680 : directEndpoint [5,4,4,3,2,2,1,1] [4,3,3,3,3,2,1,1,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],0),([5,3,2,2,2,2,1,1],3),([5,4,4,1,1,1,1,1],-17),([5,4,4,3,2],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x256292,node240272x256292,node258320x256292,node168208x256292,by simp⟩

theorem node25744x32036 : directEndpoint [5,3,3,3,1] [3,3,3,2,1,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node27152x32036 : directEndpoint [5,5,2,2,1] [3,3,3,2,1,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205328x256292 : directEndpoint [5,5,4,3,1] [3,3,3,3,2,1,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],2),([5,5,2,2,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32036,node27152x32036,by simp⟩

theorem node27264x32036 : directEndpoint [8,2,2,2,1] [3,3,3,2,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x32036 : directEndpoint [8,3,2,1,1] [3,3,3,2,1,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x256292 : directEndpoint [8,3,3,3,1] [3,3,3,3,2,1,1,1,1] = (17 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],2),([8,2,2,2,1],12),([8,3,2,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32036,node27264x32036,node29824x32036,by simp⟩

theorem node237696x256292 : directEndpoint [8,6,2,1,1] [3,3,3,3,2,1,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x256292 : directEndpoint [8,6,4] [3,3,3,3,2,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4100680 : directEndpoint [8,6,4,3,1] [4,3,3,3,3,2,1,1,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-4),([8,3,3,3,1],17),([8,6,2,1,1],-3),([8,6,4],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x256292,node205952x256292,node237696x256292,node139392x256292,by simp⟩

theorem node122822784x131221776 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,3,3,3,3,2,1,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-10),([8,6,4,3,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4100680,node3285120x4100680,by simp⟩

theorem pass131221776 : sourceCheck [5,4,3,3,3,3,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131221776]
  decide +kernel

theorem node239908x174372 : directEndpoint [3,3,3,3,2,2,1,1] [3,3,3,3,2,2,2] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x174372 : directEndpoint [5,3,2,2,2,2,1,1] [3,3,3,3,2,2,2] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32400x21796 : directEndpoint [5,3,2,1,1,1,1,1] [3,3,3,2,2,2] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4068x2724 : directEndpoint [3,3,1,1,1,1,1,1] [3,3,2,2,2] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4080x2724 : directEndpoint [5,1,1,1,1,1,1,1] [3,3,2,2,2] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3856x2724 : directEndpoint [5,4,1,1,1] [3,3,2,2,2] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32528x21796 : directEndpoint [5,4,1,1,1,1,1,1] [3,3,3,2,2,2] = (12 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],-5),([5,1,1,1,1,1,1,1],1),([5,4,1,1,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x2724,node4080x2724,node3856x2724,by simp⟩

theorem node28944x21796 : directEndpoint [5,4,4,1,1] [3,3,3,2,2,2] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x174372 : directEndpoint [5,4,4,1,1,1,1,1] [3,3,3,3,2,2,2] = (19 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-1),([5,4,1,1,1,1,1,1],12),([5,4,4,1,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x21796,node32528x21796,node28944x21796,by simp⟩

theorem node21776x21796 : directEndpoint [5,4,2,2,2] [3,3,3,2,2,2] = (14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node168208x174372 : directEndpoint [5,4,4,3,2] [3,3,3,3,2,2,2] = (-20 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],14),([5,4,4,1,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x21796,node28944x21796,by simp⟩

theorem node3838224x2789960 : directEndpoint [5,4,4,3,2,2,1,1] [4,3,3,3,3,2,2,2] = (-2 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],0),([5,3,2,2,2,2,1,1],-1),([5,4,4,1,1,1,1,1],19),([5,4,4,3,2],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x174372,node240272x174372,node258320x174372,node168208x174372,by simp⟩

theorem node25744x21796 : directEndpoint [5,3,3,3,1] [3,3,3,2,2,2] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node27152x21796 : directEndpoint [5,5,2,2,1] [3,3,3,2,2,2] = (-14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205328x174372 : directEndpoint [5,5,4,3,1] [3,3,3,3,2,2,2] = (20 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],-6),([5,5,2,2,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x21796,node27152x21796,by simp⟩

theorem node27264x21796 : directEndpoint [8,2,2,2,1] [3,3,3,2,2,2] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x21796 : directEndpoint [8,3,2,1,1] [3,3,3,2,2,2] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x174372 : directEndpoint [8,3,3,3,1] [3,3,3,3,2,2,2] = (-19 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],-6),([8,2,2,2,1],-12),([8,3,2,1,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x21796,node27264x21796,node29824x21796,by simp⟩

theorem node237696x174372 : directEndpoint [8,6,2,1,1] [3,3,3,3,2,2,2] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x174372 : directEndpoint [8,6,4] [3,3,3,3,2,2,2] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x2789960 : directEndpoint [8,6,4,3,1] [4,3,3,3,3,2,2,2] = (-2 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],20),([8,3,3,3,1],-19),([8,6,2,1,1],1),([8,6,4],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x174372,node205952x174372,node237696x174372,node139392x174372,by simp⟩

theorem node122822784x89278736 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,3,3,3,3,2,2,2] = (4 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-2),([8,6,4,3,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x2789960,node3285120x2789960,by simp⟩

theorem pass89278736 : sourceCheck [5,4,3,3,3,3,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89278736]
  decide +kernel

theorem node239908x215332 : directEndpoint [3,3,3,3,2,2,1,1] [3,3,3,3,3,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x215332 : directEndpoint [5,3,2,2,2,2,1,1] [3,3,3,3,3,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32400x26916 : directEndpoint [5,3,2,1,1,1,1,1] [3,3,3,3,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4068x3364 : directEndpoint [3,3,1,1,1,1,1,1] [3,3,3,2,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4080x3364 : directEndpoint [5,1,1,1,1,1,1,1] [3,3,3,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3856x3364 : directEndpoint [5,4,1,1,1] [3,3,3,2,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32528x26916 : directEndpoint [5,4,1,1,1,1,1,1] [3,3,3,3,2,1] = (-3 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],1),([5,1,1,1,1,1,1,1],0),([5,4,1,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x3364,node4080x3364,node3856x3364,by simp⟩

theorem node28944x26916 : directEndpoint [5,4,4,1,1] [3,3,3,3,2,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x215332 : directEndpoint [5,4,4,1,1,1,1,1] [3,3,3,3,3,2,1] = (-5 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],0),([5,4,1,1,1,1,1,1],-3),([5,4,4,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x26916,node32528x26916,node28944x26916,by simp⟩

theorem node21776x26916 : directEndpoint [5,4,2,2,2] [3,3,3,3,2,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node168208x215332 : directEndpoint [5,4,4,3,2] [3,3,3,3,3,2,1] = (10 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],-8),([5,4,4,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x26916,node28944x26916,by simp⟩

theorem node3838224x3445320 : directEndpoint [5,4,4,3,2,2,1,1] [4,3,3,3,3,3,2,1] = (5 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],0),([5,3,2,2,2,2,1,1],0),([5,4,4,1,1,1,1,1],-5),([5,4,4,3,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x215332,node240272x215332,node258320x215332,node168208x215332,by simp⟩

theorem node25744x26916 : directEndpoint [5,3,3,3,1] [3,3,3,3,2,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node27152x26916 : directEndpoint [5,5,2,2,1] [3,3,3,3,2,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205328x215332 : directEndpoint [5,5,4,3,1] [3,3,3,3,3,2,1] = (-10 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],2),([5,5,2,2,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x26916,node27152x26916,by simp⟩

theorem node27264x26916 : directEndpoint [8,2,2,2,1] [3,3,3,3,2,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x26916 : directEndpoint [8,3,2,1,1] [3,3,3,3,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x215332 : directEndpoint [8,3,3,3,1] [3,3,3,3,3,2,1] = (5 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],2),([8,2,2,2,1],3),([8,3,2,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x26916,node27264x26916,node29824x26916,by simp⟩

theorem node237696x215332 : directEndpoint [8,6,2,1,1] [3,3,3,3,3,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x215332 : directEndpoint [8,6,4] [3,3,3,3,3,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x3445320 : directEndpoint [8,6,4,3,1] [4,3,3,3,3,3,2,1] = (5 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-10),([8,3,3,3,1],5),([8,6,2,1,1],0),([8,6,4],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x215332,node205952x215332,node237696x215332,node139392x215332,by simp⟩

theorem node122822784x110250256 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,3,3,3,3,3,2,1] = (-10 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],5),([8,6,4,3,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3445320,node3285120x3445320,by simp⟩

theorem pass110250256 : sourceCheck [5,4,3,3,3,3,3,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x110250256]
  decide +kernel

theorem node239908x262136 : directEndpoint [3,3,3,3,2,2,1,1] [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (12012 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x262136 : directEndpoint [5,3,2,2,2,2,1,1] [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (20020 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x262136 : directEndpoint [5,4,4,1,1,1,1,1] [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-28028 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node168208x262136 : directEndpoint [5,4,4,3,2] [4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (20020 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x4194184 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (24024 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],12012),([5,3,2,2,2,2,1,1],20020),([5,4,4,1,1,1,1,1],-28028),([5,4,4,3,2],20020)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x262136,node240272x262136,node258320x262136,node168208x262136,by simp⟩

theorem node3285120x4194184 : directEndpoint [8,6,4,3,1] [4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (24024 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134213904 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-48048 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],24024),([8,6,4,3,1],24024)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4194184,node3285120x4194184,by simp⟩

theorem pass134213904 : sourceCheck [5,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134213904]
  decide +kernel


def rows51 : List (List ℕ) := [[5,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]]
theorem src51 : rows51.all sourceCheck = true := by
  simp only [rows51,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass134214992,by decide +kernel,pass134174032⟩
theorem norm51 : (rows51.map (sourceTerm 27 X)).sum = (23066092987128736376832000 : ℤ) := by decide +kernel
theorem pos51 : (rows51.map (finiteEnergyTerm 27 X true)).sum = (1672768132101964830357212751355392000 : ℤ) := by decide +kernel
theorem neg51 : (rows51.map (finiteEnergyTerm 27 X false)).sum = (2066539886717892840343921455816192000 : ℤ) := by decide +kernel

def rows52 : List (List ℕ) := [[5,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,2,2,2,1,1,1,1,1,1],[5,2,2,2,2,2,2,2,2,2,1,1,1,1],[5,2,2,2,2,2,2,2,2,2,2,1,1],[5,2,2,2,2,2,2,2,2,2,2,2]]
theorem src52 : rows52.all sourceCheck = true := by
  simp only [rows52,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass133518672,by decide +kernel,pass123032912,by decide +kernel⟩
theorem norm52 : (rows52.map (sourceTerm 27 X)).sum = (20768460009840173030400000 : ℤ) := by decide +kernel
theorem pos52 : (rows52.map (finiteEnergyTerm 27 X true)).sum = (21405393521374058285683016142720000000 : ℤ) := by decide +kernel
theorem neg52 : (rows52.map (finiteEnergyTerm 27 X false)).sum = (21759941339390268350859599556480000000 : ℤ) := by decide +kernel

def rows53 : List (List ℕ) := [[5,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src53 : rows53.all sourceCheck = true := by decide +kernel
theorem norm53 : (rows53.map (sourceTerm 27 X)).sum = (6599925346505381130240000 : ℤ) := by decide +kernel
theorem pos53 : (rows53.map (finiteEnergyTerm 27 X true)).sum = (7299299130662732045302756750588784640000 : ℤ) := by decide +kernel
theorem neg53 : (rows53.map (finiteEnergyTerm 27 X false)).sum = (7299298252712150775660055559581347840000 : ℤ) := by decide +kernel

def rows54 : List (List ℕ) := [[5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,2,2,1,1,1,1,1,1,1],[5,3,2,2,2,2,2,2,2,1,1,1,1,1],[5,3,2,2,2,2,2,2,2,2,1,1,1]]
theorem src54 : rows54.all sourceCheck = true := by
  simp only [rows54,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass134216336,by decide +kernel,pass134195856,by decide +kernel,pass133868176,by decide +kernel,pass128625296⟩
theorem norm54 : (rows54.map (sourceTerm 27 X)).sum = (42502156382736186200064000 : ℤ) := by decide +kernel
theorem pos54 : (rows54.map (finiteEnergyTerm 27 X true)).sum = (4485258327540850933015700383481856000 : ℤ) := by decide +kernel
theorem neg54 : (rows54.map (finiteEnergyTerm 27 X false)).sum = (4479604507089503792107043485925376000 : ℤ) := by decide +kernel

def rows55 : List (List ℕ) := [[5,3,2,2,2,2,2,2,2,2,2,1],[5,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,2,2,1,1,1,1,1,1,1,1],[5,3,3,2,2,2,2,2,1,1,1,1,1,1],[5,3,3,2,2,2,2,2,2,1,1,1,1],[5,3,3,2,2,2,2,2,2,2,1,1],[5,3,3,2,2,2,2,2,2,2,2],[5,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,3,2,2,1,1,1,1,1,1,1,1,1],[5,3,3,3,2,2,2,1,1,1,1,1,1,1],[5,3,3,3,2,2,2,2,1,1,1,1,1]]
theorem src55 : rows55.all sourceCheck = true := by
  simp only [rows55,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,pass134206608,by decide +kernel,pass134042768,by decide +kernel,by decide +kernel,by decide +kernel,pass89478288,pass134210704,by decide +kernel,pass134128784,by decide +kernel,pass132818064⟩
theorem norm55 : (rows55.map (sourceTerm 27 X)).sum = (24503205677613781966848000 : ℤ) := by decide +kernel
theorem pos55 : (rows55.map (finiteEnergyTerm 27 X true)).sum = (676967925821216621765486324723712000 : ℤ) := by decide +kernel
theorem neg55 : (rows55.map (finiteEnergyTerm 27 X false)).sum = (676940674900333354228370460487680000 : ℤ) := by decide +kernel

def rows56 : List (List ℕ) := [[5,3,3,3,2,2,2,2,2,1,1,1],[5,3,3,3,2,2,2,2,2,2,1],[5,3,3,3,3,1,1,1,1,1,1,1,1,1,1],[5,3,3,3,3,2,1,1,1,1,1,1,1,1],[5,3,3,3,3,2,2,1,1,1,1,1,1],[5,3,3,3,3,2,2,2,1,1,1,1],[5,3,3,3,3,2,2,2,2,1,1],[5,3,3,3,3,2,2,2,2,2],[5,3,3,3,3,3,1,1,1,1,1,1,1],[5,3,3,3,3,3,2,1,1,1,1,1],[5,3,3,3,3,3,2,2,1,1,1],[5,3,3,3,3,3,2,2,2,1],[5,3,3,3,3,3,3,1,1,1,1],[5,3,3,3,3,3,3,2,1,1],[5,3,3,3,3,3,3,2,2],[5,3,3,3,3,3,3,3,1]]
theorem src56 : rows56.all sourceCheck = true := by
  simp only [rows56,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass111846544,pass134161552,by decide +kernel,pass133506192,by decide +kernel,pass123020432,by decide +kernel,pass133768336,by decide +kernel,pass128525456,by decide +kernel,pass130622608,by decide +kernel,pass88679568,by decide +kernel⟩
theorem norm56 : (rows56.map (sourceTerm 27 X)).sum = (5059621528780721430528000 : ℤ) := by decide +kernel
theorem pos56 : (rows56.map (finiteEnergyTerm 27 X true)).sum = (13997391450282883780468531200000 : ℤ) := by decide +kernel
theorem neg56 : (rows56.map (finiteEnergyTerm 27 X false)).sum = (13908394350304917103514345472000 : ℤ) := by decide +kernel

def rows57 : List (List ℕ) := [[5,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,2,2,1,1,1,1,1,1,1,1]]
theorem src57 : rows57.all sourceCheck = true := by
  simp only [rows57,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass134216976,by decide +kernel,pass134206736,by decide +kernel,pass134042896⟩
theorem norm57 : (rows57.map (sourceTerm 27 X)).sum = (112737417343211322934272000 : ℤ) := by decide +kernel
theorem pos57 : (rows57.map (finiteEnergyTerm 27 X true)).sum = (378442711961874674561845340216322048000 : ℤ) := by decide +kernel
theorem neg57 : (rows57.map (finiteEnergyTerm 27 X false)).sum = (378463146223040688573739867944019968000 : ℤ) := by decide +kernel

def rows58 : List (List ℕ) := [[5,4,2,2,2,2,2,2,1,1,1,1,1,1],[5,4,2,2,2,2,2,2,2,1,1,1,1],[5,4,2,2,2,2,2,2,2,2,1,1],[5,4,2,2,2,2,2,2,2,2,2],[5,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1],[5,4,3,2,2,2,1,1,1,1,1,1,1,1,1],[5,4,3,2,2,2,2,1,1,1,1,1,1,1],[5,4,3,2,2,2,2,2,1,1,1,1,1],[5,4,3,2,2,2,2,2,2,1,1,1],[5,4,3,2,2,2,2,2,2,2,1],[5,4,3,3,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,3,3,2,1,1,1,1,1,1,1,1,1,1],[5,4,3,3,2,2,1,1,1,1,1,1,1,1],[5,4,3,3,2,2,2,1,1,1,1,1,1]]
theorem src58 : rows58.all sourceCheck = true := by
  simp only [rows58,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass131421456,by decide +kernel,pass89478416,by decide +kernel,pass134211856,by decide +kernel,pass134129936,by decide +kernel,pass132819216,by decide +kernel,pass111847696,by decide +kernel,pass134170896,by decide +kernel,pass133515536⟩
theorem norm58 : (rows58.map (sourceTerm 27 X)).sum = (66909724233399744592896000 : ℤ) := by decide +kernel
theorem pos58 : (rows58.map (finiteEnergyTerm 27 X true)).sum = (165129395938475807207275373795328000 : ℤ) := by decide +kernel
theorem neg58 : (rows58.map (finiteEnergyTerm 27 X false)).sum = (168534473346256988426441069500416000 : ℤ) := by decide +kernel

def rows59 : List (List ℕ) := [[5,4,3,3,2,2,2,2,1,1,1,1],[5,4,3,3,2,2,2,2,2,1,1],[5,4,3,3,2,2,2,2,2,2],[5,4,3,3,3,1,1,1,1,1,1,1,1,1],[5,4,3,3,3,2,1,1,1,1,1,1,1],[5,4,3,3,3,2,2,1,1,1,1,1],[5,4,3,3,3,2,2,2,1,1,1],[5,4,3,3,3,2,2,2,2,1],[5,4,3,3,3,3,1,1,1,1,1,1],[5,4,3,3,3,3,2,1,1,1,1],[5,4,3,3,3,3,2,2,1,1],[5,4,3,3,3,3,2,2,2],[5,4,3,3,3,3,3,1,1,1],[5,4,3,3,3,3,3,2,1],[5,4,3,3,3,3,3,3],[5,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src59 : rows59.all sourceCheck = true := by
  simp only [rows59,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass123029776,by decide +kernel,by decide +kernel,pass133843216,by decide +kernel,pass128600336,by decide +kernel,by decide +kernel,pass131221776,by decide +kernel,pass89278736,by decide +kernel,pass110250256,by decide +kernel,pass134213904⟩
theorem norm59 : (rows59.map (sourceTerm 27 X)).sum = (13192791949324660248576000 : ℤ) := by decide +kernel
theorem pos59 : (rows59.map (finiteEnergyTerm 27 X true)).sum = (4160408307044254999624942571520000 : ℤ) := by decide +kernel
theorem neg59 : (rows59.map (finiteEnergyTerm 27 X false)).sum = (4163600474454064807773746712576000 : ℤ) := by decide +kernel

#print axioms neg59
end
end KiwiLean.S0047.FiniteAtlas27
