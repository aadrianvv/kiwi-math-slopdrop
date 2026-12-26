import KiwiLean.S0047.FiniteAtlas27Source8
namespace KiwiLean.S0047.FiniteAtlas27
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node120136x74888 : directEndpoint [4,3,2,2,2,2,1,1] [4,4,3,3,3] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x74888 : directEndpoint [8,3,1,1,1,1,1,1] [4,4,3,3,3] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x74888 : directEndpoint [8,3,2,2,2] [4,4,3,3,3] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1198216 : directEndpoint [8,3,2,2,2,2,1,1] [4,4,4,3,3,3] = (-2 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-1),([8,3,1,1,1,1,1,1],1),([8,3,2,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x74888,node130176x74888,node87168x74888,by simp⟩

theorem node129552x74888 : directEndpoint [5,5,2,1,1,1,1,1] [4,4,3,3,3] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x74888 : directEndpoint [8,2,2,1,1,1,1,1] [4,4,3,3,3] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x74888 : directEndpoint [8,6,2,1] [4,4,3,3,3] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1198216 : directEndpoint [8,6,2,1,1,1,1,1] [4,4,4,3,3,3] = (2 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],0),([8,2,2,1,1,1,1,1],1),([8,6,2,1],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x74888,node129664x74888,node106624x74888,by simp⟩

theorem node122822784x76685856 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,4,4,3,3,3] = (-4 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-2),([8,6,2,1,1,1,1,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1198216,node2072704x1198216,by simp⟩

theorem pass76685856 : sourceCheck [6,4,4,4,3,3,3] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x76685856]
  decide +kernel

theorem node120136x125064 : directEndpoint [4,3,2,2,2,2,1,1] [4,4,4,2,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x125064 : directEndpoint [8,3,1,1,1,1,1,1] [4,4,4,2,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x125064 : directEndpoint [8,3,2,2,2] [4,4,4,2,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2001032 : directEndpoint [8,3,2,2,2,2,1,1] [4,4,4,4,2,1,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],6),([8,3,1,1,1,1,1,1],-6),([8,3,2,2,2],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x125064,node130176x125064,node87168x125064,by simp⟩

theorem node129552x125064 : directEndpoint [5,5,2,1,1,1,1,1] [4,4,4,2,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x125064 : directEndpoint [8,2,2,1,1,1,1,1] [4,4,4,2,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x125064 : directEndpoint [8,6,2,1] [4,4,4,2,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2001032 : directEndpoint [8,6,2,1,1,1,1,1] [4,4,4,4,2,1,1,1] = (-16 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],4),([8,2,2,1,1,1,1,1],-6),([8,6,2,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x125064,node129664x125064,node106624x125064,by simp⟩

theorem node122822784x128066080 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,4,4,4,2,1,1,1] = (32 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],16),([8,6,2,1,1,1,1,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2001032,node2072704x2001032,by simp⟩

theorem pass128066080 : sourceCheck [6,4,4,4,4,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128066080]
  decide +kernel

theorem node120136x84104 : directEndpoint [4,3,2,2,2,2,1,1] [4,4,4,3,2] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x84104 : directEndpoint [8,3,1,1,1,1,1,1] [4,4,4,3,2] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node87168x84104 : directEndpoint [8,3,2,2,2] [4,4,4,3,2] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1345672 : directEndpoint [8,3,2,2,2,2,1,1] [4,4,4,4,3,2] = (-8 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],-3),([8,3,1,1,1,1,1,1],3),([8,3,2,2,2],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x84104,node130176x84104,node87168x84104,by simp⟩

theorem node129552x84104 : directEndpoint [5,5,2,1,1,1,1,1] [4,4,4,3,2] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x84104 : directEndpoint [8,2,2,1,1,1,1,1] [4,4,4,3,2] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node106624x84104 : directEndpoint [8,6,2,1] [4,4,4,3,2] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1345672 : directEndpoint [8,6,2,1,1,1,1,1] [4,4,4,4,3,2] = (8 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],-2),([8,2,2,1,1,1,1,1],3),([8,6,2,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x84104,node129664x84104,node106624x84104,by simp⟩

theorem node122822784x86123040 : directEndpoint [8,6,4,3,2,2,1,1] [6,4,4,4,4,3,2] = (-16 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-8),([8,6,2,1,1,1,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1345672,node2072704x1345672,by simp⟩

theorem pass86123040 : sourceCheck [6,4,4,4,4,3,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x86123040]
  decide +kernel

theorem node54400x65534 : directEndpoint [8,3,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (48048 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2097104 : directEndpoint [8,3,2,2,2,2,1,1] [5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-67496 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-19448),([8,3,2,2,1],48048)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65534,node54400x65534,by simp⟩

theorem node2072704x2097104 : directEndpoint [8,6,2,1,1,1,1,1] [5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (67496 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134214688 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-134992 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-67496),([8,6,2,1,1,1,1,1],67496)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2097104,node2072704x2097104,by simp⟩

theorem pass134214688 : sourceCheck [6,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134214688]
  decide +kernel

theorem node1922176x2096464 : directEndpoint [8,3,2,2,2,2,1,1] [5,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-528 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-1464),([8,3,2,2,1],-936)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65514,node54400x65514,by simp⟩

theorem node2072704x2096464 : directEndpoint [8,6,2,1,1,1,1,1] [5,2,2,2,1,1,1,1,1,1,1,1,1,1] = (528 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],936),([8,6,2],1464)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x65514,node41088x65514,by simp⟩

theorem node122822784x134173728 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1056 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-528),([8,6,2,1,1,1,1,1],528)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2096464,node2072704x2096464,by simp⟩

theorem pass134173728 : sourceCheck [6,5,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134173728]
  decide +kernel

theorem node1922176x2086224 : directEndpoint [8,3,2,2,2,2,1,1] [5,2,2,2,2,2,1,1,1,1,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-120),([8,3,2,2,1],160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65194,node54400x65194,by simp⟩

theorem node2072704x2086224 : directEndpoint [8,6,2,1,1,1,1,1] [5,2,2,2,2,2,1,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],-160),([8,6,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x65194,node41088x65194,by simp⟩

theorem node122822784x133518368 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,2,2,2,2,2,1,1,1,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-280),([8,6,2,1,1,1,1,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2086224,node2072704x2086224,by simp⟩

theorem pass133518368 : sourceCheck [6,5,2,2,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133518368]
  decide +kernel

theorem node60068x65524 : directEndpoint [3,3,2,2,2,2,1,1] [3,2,1,1,1,1,1,1,1,1,1,1,1] = (-1100 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x65524 : directEndpoint [8,3,2,2,1] [3,2,1,1,1,1,1,1,1,1,1,1,1] = (-1650 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2096784 : directEndpoint [8,3,2,2,2,2,1,1] [5,3,2,1,1,1,1,1,1,1,1,1,1,1] = (550 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-1100),([8,3,2,2,1],-1650)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65524,node54400x65524,by simp⟩

theorem node64784x65524 : directEndpoint [5,4,2,1,1,1,1,1] [3,2,1,1,1,1,1,1,1,1,1,1,1] = (1650 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node41088x65524 : directEndpoint [8,6,2] [3,2,1,1,1,1,1,1,1,1,1,1,1] = (1100 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2096784 : directEndpoint [8,6,2,1,1,1,1,1] [5,3,2,1,1,1,1,1,1,1,1,1,1,1] = (-550 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],1650),([8,6,2],1100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x65524,node41088x65524,by simp⟩

theorem node122822784x134194208 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,3,2,1,1,1,1,1,1,1,1,1,1,1] = (1100 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],550),([8,6,2,1,1,1,1,1],-550)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2096784,node2072704x2096784,by simp⟩

theorem pass134194208 : sourceCheck [6,5,3,2,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134194208]
  decide +kernel

theorem node60068x65364 : directEndpoint [3,3,2,2,2,2,1,1] [3,2,2,2,1,1,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x8170,by simp⟩

theorem node54400x65364 : directEndpoint [8,3,2,2,1] [3,2,2,2,1,1,1,1,1,1,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2091664 : directEndpoint [8,3,2,2,2,2,1,1] [5,3,2,2,2,1,1,1,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-60),([8,3,2,2,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65364,node54400x65364,by simp⟩

theorem node64784x65364 : directEndpoint [5,4,2,1,1,1,1,1] [3,2,2,2,1,1,1,1,1,1,1] = (-30 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],-60),([5,4,2,1,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x8170,node7440x8170,by simp⟩

theorem node41088x65364 : directEndpoint [8,6,2] [3,2,2,2,1,1,1,1,1,1,1] = (60 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2091664 : directEndpoint [8,6,2,1,1,1,1,1] [5,3,2,2,2,1,1,1,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],-30),([8,6,2],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x65364,node41088x65364,by simp⟩

theorem node122822784x133866528 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,3,2,2,2,1,1,1,1,1,1,1] = (-180 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-90),([8,6,2,1,1,1,1,1],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2091664,node2072704x2091664,by simp⟩

theorem pass133866528 : sourceCheck [6,5,3,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133866528]
  decide +kernel

theorem node60068x62804 : directEndpoint [3,3,2,2,2,2,1,1] [3,2,2,2,2,2,1,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x7850,by simp⟩

theorem node54400x62804 : directEndpoint [8,3,2,2,1] [3,2,2,2,2,2,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2009744 : directEndpoint [8,3,2,2,2,2,1,1] [5,3,2,2,2,2,2,1,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-12),([8,3,2,2,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x62804,node54400x62804,by simp⟩

theorem node64784x62804 : directEndpoint [5,4,2,1,1,1,1,1] [3,2,2,2,2,2,1,1,1] = (2 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1,1],-12),([5,4,2,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8100x7850,node7440x7850,by simp⟩

theorem node41088x62804 : directEndpoint [8,6,2] [3,2,2,2,2,2,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2009744 : directEndpoint [8,6,2,1,1,1,1,1] [5,3,2,2,2,2,2,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],2),([8,6,2],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x62804,node41088x62804,by simp⟩

theorem node122822784x128623648 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,3,2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-10),([8,6,2,1,1,1,1,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2009744,node2072704x2009744,by simp⟩

theorem pass128623648 : sourceCheck [6,5,3,2,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128623648]
  decide +kernel

theorem node60068x65444 : directEndpoint [3,3,2,2,2,2,1,1] [3,3,2,1,1,1,1,1,1,1,1] = (-50 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x65444 : directEndpoint [8,3,2,2,1] [3,3,2,1,1,1,1,1,1,1,1] = (-120 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2094224 : directEndpoint [8,3,2,2,2,2,1,1] [5,3,3,2,1,1,1,1,1,1,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-50),([8,3,2,2,1],-120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65444,node54400x65444,by simp⟩

theorem node64784x65444 : directEndpoint [5,4,2,1,1,1,1,1] [3,3,2,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node41088x65444 : directEndpoint [8,6,2] [3,3,2,1,1,1,1,1,1,1,1] = (50 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2094224 : directEndpoint [8,6,2,1,1,1,1,1] [5,3,3,2,1,1,1,1,1,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],120),([8,6,2],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x65444,node41088x65444,by simp⟩

theorem node122822784x134030368 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,3,3,2,1,1,1,1,1,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],70),([8,6,2,1,1,1,1,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2094224,node2072704x2094224,by simp⟩

theorem pass134030368 : sourceCheck [6,5,3,3,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134030368]
  decide +kernel

theorem node60068x64164 : directEndpoint [3,3,2,2,2,2,1,1] [3,3,2,2,2,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x64164 : directEndpoint [8,3,2,2,1] [3,3,2,2,2,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2053264 : directEndpoint [8,3,2,2,2,2,1,1] [5,3,3,2,2,2,1,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-6),([8,3,2,2,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x64164,node54400x64164,by simp⟩

theorem node64784x64164 : directEndpoint [5,4,2,1,1,1,1,1] [3,3,2,2,2,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node41088x64164 : directEndpoint [8,6,2] [3,3,2,2,2,1,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2053264 : directEndpoint [8,6,2,1,1,1,1,1] [5,3,3,2,2,2,1,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],12),([8,6,2],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x64164,node41088x64164,by simp⟩

theorem node122822784x131408928 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,3,3,2,2,2,1,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],6),([8,6,2,1,1,1,1,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2053264,node2072704x2053264,by simp⟩

theorem pass131408928 : sourceCheck [6,5,3,3,2,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131408928]
  decide +kernel

theorem node60068x43684 : directEndpoint [3,3,2,2,2,2,1,1] [3,3,2,2,2,2,2] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x43684 : directEndpoint [8,3,2,2,1] [3,3,2,2,2,2,2] = (16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1397904 : directEndpoint [8,3,2,2,2,2,1,1] [5,3,3,2,2,2,2,2] = (-10 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],6),([8,3,2,2,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x43684,node54400x43684,by simp⟩

theorem node64784x43684 : directEndpoint [5,4,2,1,1,1,1,1] [3,3,2,2,2,2,2] = (-16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node41088x43684 : directEndpoint [8,6,2] [3,3,2,2,2,2,2] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1397904 : directEndpoint [8,6,2,1,1,1,1,1] [5,3,3,2,2,2,2,2] = (10 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],-16),([8,6,2],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x43684,node41088x43684,by simp⟩

theorem node122822784x89465888 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,3,3,2,2,2,2,2] = (-20 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-10),([8,6,2,1,1,1,1,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1397904,node2072704x1397904,by simp⟩

theorem pass89465888 : sourceCheck [6,5,3,3,2,2,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89465888]
  decide +kernel

theorem node60068x64804 : directEndpoint [3,3,2,2,2,2,1,1] [3,3,3,2,1,1,1,1,1] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x64804 : directEndpoint [8,3,2,2,1] [3,3,3,2,1,1,1,1,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2073744 : directEndpoint [8,3,2,2,2,2,1,1] [5,3,3,3,2,1,1,1,1,1] = (-5 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],10),([8,3,2,2,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x64804,node54400x64804,by simp⟩

theorem node64784x64804 : directEndpoint [5,4,2,1,1,1,1,1] [3,3,3,2,1,1,1,1,1] = (-15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node41088x64804 : directEndpoint [8,6,2] [3,3,3,2,1,1,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2073744 : directEndpoint [8,6,2,1,1,1,1,1] [5,3,3,3,2,1,1,1,1,1] = (5 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],-15),([8,6,2],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x64804,node41088x64804,by simp⟩

theorem node122822784x132719648 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,3,3,3,2,1,1,1,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-5),([8,6,2,1,1,1,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2073744,node2072704x2073744,by simp⟩

theorem pass132719648 : sourceCheck [6,5,3,3,3,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132719648]
  decide +kernel

theorem node60068x54564 : directEndpoint [3,3,2,2,2,2,1,1] [3,3,3,2,2,2,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x54564 : directEndpoint [8,3,2,2,1] [3,3,3,2,2,2,1] = (-9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1746064 : directEndpoint [8,3,2,2,2,2,1,1] [5,3,3,3,2,2,2,1] = (3 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-6),([8,3,2,2,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x54564,node54400x54564,by simp⟩

theorem node64784x54564 : directEndpoint [5,4,2,1,1,1,1,1] [3,3,3,2,2,2,1] = (9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node41088x54564 : directEndpoint [8,6,2] [3,3,3,2,2,2,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1746064 : directEndpoint [8,6,2,1,1,1,1,1] [5,3,3,3,2,2,2,1] = (-3 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],9),([8,6,2],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x54564,node41088x54564,by simp⟩

theorem node122822784x111748128 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,3,3,3,2,2,2,1] = (6 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],3),([8,6,2,1,1,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1746064,node2072704x1746064,by simp⟩

theorem pass111748128 : sourceCheck [6,5,3,3,3,2,2,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x111748128]
  decide +kernel

theorem node60068x59684 : directEndpoint [3,3,2,2,2,2,1,1] [3,3,3,3,2,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x59684 : directEndpoint [8,3,2,2,1] [3,3,3,3,2,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1909904 : directEndpoint [8,3,2,2,2,2,1,1] [5,3,3,3,3,2,1,1] = (1 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-2),([8,3,2,2,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x59684,node54400x59684,by simp⟩

theorem node64784x59684 : directEndpoint [5,4,2,1,1,1,1,1] [3,3,3,3,2,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node41088x59684 : directEndpoint [8,6,2] [3,3,3,3,2,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1909904 : directEndpoint [8,6,2,1,1,1,1,1] [5,3,3,3,3,2,1,1] = (-1 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],3),([8,6,2],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x59684,node41088x59684,by simp⟩

theorem node122822784x122233888 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,3,3,3,3,2,1,1] = (2 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],1),([8,6,2,1,1,1,1,1],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1909904,node2072704x1909904,by simp⟩

theorem pass122233888 : sourceCheck [6,5,3,3,3,3,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x122233888]
  decide +kernel

theorem node1922176x2096912 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,1,1,1,1,1,1,1,1,1,1,1,1] = (-6292 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2096912 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,1,1,1,1,1,1,1,1,1,1,1,1] = (6292 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134202400 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,1,1,1,1,1,1,1,1,1,1,1,1] = (-12584 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-6292),([8,6,2,1,1,1,1,1],6292)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2096912,node2072704x2096912,by simp⟩

theorem pass134202400 : sourceCheck [6,5,4,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134202400]
  decide +kernel

theorem node60068x65448 : directEndpoint [3,3,2,2,2,2,1,1] [4,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],56),([3,3,2,2,2],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x4090,node2724x4090,by simp⟩

theorem node54400x65448 : directEndpoint [8,3,2,2,1] [4,2,2,1,1,1,1,1,1,1,1] = (140 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2094352 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,2,2,1,1,1,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],0),([8,3,2,2,1],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65448,node54400x65448,by simp⟩

theorem node3344x4090 : directEndpoint [5,4,2,1] [2,2,1,1,1,1,1,1,1,1] = (35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x65448 : directEndpoint [5,4,2,1,1,1,1,1] [4,2,2,1,1,1,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],111),([5,1,1,1,1,1,1,1],-6),([5,4,2,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x4090,node4080x4090,node3344x4090,by simp⟩

theorem node41088x65448 : directEndpoint [8,6,2] [4,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2094352 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,2,2,1,1,1,1,1,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],-140),([8,6,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x65448,node41088x65448,by simp⟩

theorem node122822784x134038560 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,2,2,1,1,1,1,1,1,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-140),([8,6,2,1,1,1,1,1],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2094352,node2072704x2094352,by simp⟩

theorem pass134038560 : sourceCheck [6,5,4,2,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134038560]
  decide +kernel

theorem node60068x64168 : directEndpoint [3,3,2,2,2,2,1,1] [4,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],8),([3,3,2,2,2],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x4010,node2724x4010,by simp⟩

theorem node54400x64168 : directEndpoint [8,3,2,2,1] [4,2,2,2,2,1,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2053392 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,2,2,2,2,1,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],0),([8,3,2,2,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x64168,node54400x64168,by simp⟩

theorem node3344x4010 : directEndpoint [5,4,2,1] [2,2,2,2,1,1,1,1] = (7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x64168 : directEndpoint [5,4,2,1,1,1,1,1] [4,2,2,2,2,1,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],3),([5,1,1,1,1,1,1,1],-6),([5,4,2,1],7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x4010,node4080x4010,node3344x4010,by simp⟩

theorem node41088x64168 : directEndpoint [8,6,2] [4,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2053392 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,2,2,2,2,1,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],-4),([8,6,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x64168,node41088x64168,by simp⟩

theorem node122822784x131417120 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,2,2,2,2,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-4),([8,6,2,1,1,1,1,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2053392,node2072704x2053392,by simp⟩

theorem pass131417120 : sourceCheck [6,5,4,2,2,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131417120]
  decide +kernel

theorem node60068x43688 : directEndpoint [3,3,2,2,2,2,1,1] [4,2,2,2,2,2,2] = (-64 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],24),([3,3,2,2,2],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x2730,node2724x2730,by simp⟩

theorem node54400x43688 : directEndpoint [8,3,2,2,1] [4,2,2,2,2,2,2] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1398032 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,2,2,2,2,2,2] = (-60 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-64),([8,3,2,2,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x43688,node54400x43688,by simp⟩

theorem node3344x2730 : directEndpoint [5,4,2,1] [2,2,2,2,2,2] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x43688 : directEndpoint [5,4,2,1,1,1,1,1] [4,2,2,2,2,2,2] = (4 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],-9),([5,1,1,1,1,1,1,1],10),([5,4,2,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x2730,node4080x2730,node3344x2730,by simp⟩

theorem node41088x43688 : directEndpoint [8,6,2] [4,2,2,2,2,2,2] = (64 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1398032 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,2,2,2,2,2,2] = (60 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],4),([8,6,2],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x43688,node41088x43688,by simp⟩

theorem node122822784x89474080 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,2,2,2,2,2,2] = (-120 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-60),([8,6,2,1,1,1,1,1],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1398032,node2072704x1398032,by simp⟩

theorem pass89474080 : sourceCheck [6,5,4,2,2,2,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89474080]
  decide +kernel

theorem node60068x65480 : directEndpoint [3,3,2,2,2,2,1,1] [4,3,1,1,1,1,1,1,1,1,1] = (-160 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x65480 : directEndpoint [8,3,2,2,1] [4,3,1,1,1,1,1,1,1,1,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2095376 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,3,1,1,1,1,1,1,1,1,1] = (-190 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-160),([8,3,2,2,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65480,node54400x65480,by simp⟩

theorem node64784x65480 : directEndpoint [5,4,2,1,1,1,1,1] [4,3,1,1,1,1,1,1,1,1,1] = (-30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node41088x65480 : directEndpoint [8,6,2] [4,3,1,1,1,1,1,1,1,1,1] = (160 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2095376 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,3,1,1,1,1,1,1,1,1,1] = (190 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],-30),([8,6,2],160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x65480,node41088x65480,by simp⟩

theorem node122822784x134104096 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,3,1,1,1,1,1,1,1,1,1] = (-380 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-190),([8,6,2,1,1,1,1,1],190)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2095376,node2072704x2095376,by simp⟩

theorem pass134104096 : sourceCheck [6,5,4,3,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134104096]
  decide +kernel

theorem node60068x64840 : directEndpoint [3,3,2,2,2,2,1,1] [4,3,2,2,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x64840 : directEndpoint [8,3,2,2,1] [4,3,2,2,1,1,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2074896 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,3,2,2,1,1,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],0),([8,3,2,2,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x64840,node54400x64840,by simp⟩

theorem node64784x64840 : directEndpoint [5,4,2,1,1,1,1,1] [4,3,2,2,1,1,1,1,1] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node41088x64840 : directEndpoint [8,6,2] [4,3,2,2,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2074896 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,3,2,2,1,1,1,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],10),([8,6,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x64840,node41088x64840,by simp⟩

theorem node122822784x132793376 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,3,2,2,1,1,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],10),([8,6,2,1,1,1,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2074896,node2072704x2074896,by simp⟩

theorem pass132793376 : sourceCheck [6,5,4,3,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132793376]
  decide +kernel

theorem node60068x54600 : directEndpoint [3,3,2,2,2,2,1,1] [4,3,2,2,2,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x54600 : directEndpoint [8,3,2,2,1] [4,3,2,2,2,2,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1747216 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,3,2,2,2,2,1] = (2 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],0),([8,3,2,2,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x54600,node54400x54600,by simp⟩

theorem node64784x54600 : directEndpoint [5,4,2,1,1,1,1,1] [4,3,2,2,2,2,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node41088x54600 : directEndpoint [8,6,2] [4,3,2,2,2,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1747216 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,3,2,2,2,2,1] = (-2 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],2),([8,6,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x54600,node41088x54600,by simp⟩

theorem node122822784x111821856 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,3,2,2,2,2,1] = (4 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],2),([8,6,2,1,1,1,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1747216,node2072704x1747216,by simp⟩

theorem pass111821856 : sourceCheck [6,5,4,3,2,2,2,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x111821856]
  decide +kernel

theorem node60068x65096 : directEndpoint [3,3,2,2,2,2,1,1] [4,3,3,1,1,1,1,1,1] = (20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x65096 : directEndpoint [8,3,2,2,1] [4,3,3,1,1,1,1,1,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2083088 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,3,3,1,1,1,1,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],20),([8,3,2,2,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65096,node54400x65096,by simp⟩

theorem node64784x65096 : directEndpoint [5,4,2,1,1,1,1,1] [4,3,3,1,1,1,1,1,1] = (-30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node41088x65096 : directEndpoint [8,6,2] [4,3,3,1,1,1,1,1,1] = (-20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2083088 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,3,3,1,1,1,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],-30),([8,6,2],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x65096,node41088x65096,by simp⟩

theorem node122822784x133317664 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,3,3,1,1,1,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-10),([8,6,2,1,1,1,1,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2083088,node2072704x2083088,by simp⟩

theorem pass133317664 : sourceCheck [6,5,4,3,3,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133317664]
  decide +kernel

theorem node60068x59976 : directEndpoint [3,3,2,2,2,2,1,1] [4,3,3,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x59976 : directEndpoint [8,3,2,2,1] [4,3,3,2,2,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1919248 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,3,3,2,2,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],0),([8,3,2,2,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x59976,node54400x59976,by simp⟩

theorem node64784x59976 : directEndpoint [5,4,2,1,1,1,1,1] [4,3,3,2,2,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node41088x59976 : directEndpoint [8,6,2] [4,3,3,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1919248 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,3,3,2,2,1,1] = (2 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],-2),([8,6,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x59976,node41088x59976,by simp⟩

theorem node122822784x122831904 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,3,3,2,2,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-2),([8,6,2,1,1,1,1,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1919248,node2072704x1919248,by simp⟩

theorem pass122831904 : sourceCheck [6,5,4,3,3,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x122831904]
  decide +kernel

theorem node60068x62024 : directEndpoint [3,3,2,2,2,2,1,1] [4,3,3,3,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x62024 : directEndpoint [8,3,2,2,1] [4,3,3,3,1,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1984784 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,3,3,3,1,1,1] = (-1 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],2),([8,3,2,2,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x62024,node54400x62024,by simp⟩

theorem node64784x62024 : directEndpoint [5,4,2,1,1,1,1,1] [4,3,3,3,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node41088x62024 : directEndpoint [8,6,2] [4,3,3,3,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1984784 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,3,3,3,1,1,1] = (1 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],-3),([8,6,2],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x62024,node41088x62024,by simp⟩

theorem node122822784x127026208 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,3,3,3,1,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-1),([8,6,2,1,1,1,1,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1984784,node2072704x1984784,by simp⟩

theorem pass127026208 : sourceCheck [6,5,4,3,3,3,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x127026208]
  decide +kernel

theorem node60068x37448 : directEndpoint [3,3,2,2,2,2,1,1] [4,3,3,3,3] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x37448 : directEndpoint [8,3,2,2,1] [4,3,3,3,3] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1198352 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,3,3,3,3] = (-1 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],2),([8,3,2,2,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x37448,node54400x37448,by simp⟩

theorem node64784x37448 : directEndpoint [5,4,2,1,1,1,1,1] [4,3,3,3,3] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node41088x37448 : directEndpoint [8,6,2] [4,3,3,3,3] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1198352 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,3,3,3,3] = (1 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],-3),([8,6,2],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x37448,node41088x37448,by simp⟩

theorem node122822784x76694560 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,3,3,3,3] = (-2 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-1),([8,6,2,1,1,1,1,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1198352,node2072704x1198352,by simp⟩

theorem pass76694560 : sourceCheck [6,5,4,3,3,3,3] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x76694560]
  decide +kernel

theorem node60068x65160 : directEndpoint [3,3,2,2,2,2,1,1] [4,4,2,1,1,1,1,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x65160 : directEndpoint [8,3,2,2,1] [4,4,2,1,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2085136 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,4,2,1,1,1,1,1,1] = (-16 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-8),([8,3,2,2,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65160,node54400x65160,by simp⟩

theorem node4052x4072 : directEndpoint [3,2,2,1,1,1,1,1] [4,2,1,1,1,1,1,1] = (9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4080x4072 : directEndpoint [5,1,1,1,1,1,1,1] [4,2,1,1,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3344x4072 : directEndpoint [5,4,2,1] [4,2,1,1,1,1,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x65160 : directEndpoint [5,4,2,1,1,1,1,1] [4,4,2,1,1,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],9),([5,1,1,1,1,1,1,1],-6),([5,4,2,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x4072,node4080x4072,node3344x4072,by simp⟩

theorem node41088x65160 : directEndpoint [8,6,2] [4,4,2,1,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2085136 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,4,2,1,1,1,1,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],-8),([8,6,2],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x65160,node41088x65160,by simp⟩

theorem node122822784x133448736 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,4,2,1,1,1,1,1,1] = (-32 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-16),([8,6,2,1,1,1,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2085136,node2072704x2085136,by simp⟩

theorem pass133448736 : sourceCheck [6,5,4,4,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133448736]
  decide +kernel

theorem node60068x60040 : directEndpoint [3,3,2,2,2,2,1,1] [4,4,2,2,2,1,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x60040 : directEndpoint [8,3,2,2,1] [4,4,2,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1921296 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,4,2,2,2,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-8),([8,3,2,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x60040,node54400x60040,by simp⟩

theorem node4052x3752 : directEndpoint [3,2,2,1,1,1,1,1] [4,2,2,2,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4080x3752 : directEndpoint [5,1,1,1,1,1,1,1] [4,2,2,2,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3344x3752 : directEndpoint [5,4,2,1] [4,2,2,2,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x60040 : directEndpoint [5,4,2,1,1,1,1,1] [4,4,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],-3),([5,1,1,1,1,1,1,1],2),([5,4,2,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x3752,node4080x3752,node3344x3752,by simp⟩

theorem node41088x60040 : directEndpoint [8,6,2] [4,4,2,2,2,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1921296 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,4,2,2,2,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],0),([8,6,2],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x60040,node41088x60040,by simp⟩

theorem node122822784x122962976 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,4,2,2,2,1,1] = (-16 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-8),([8,6,2,1,1,1,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1921296,node2072704x1921296,by simp⟩

theorem pass122962976 : sourceCheck [6,5,4,4,2,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x122962976]
  decide +kernel

theorem node60068x62600 : directEndpoint [3,3,2,2,2,2,1,1] [4,4,3,2,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x62600 : directEndpoint [8,3,2,2,1] [4,4,3,2,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2003216 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,4,3,2,1,1,1] = (2 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],4),([8,3,2,2,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x62600,node54400x62600,by simp⟩

theorem node4052x3912 : directEndpoint [3,2,2,1,1,1,1,1] [4,3,2,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4080x3912 : directEndpoint [5,1,1,1,1,1,1,1] [4,3,2,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3344x3912 : directEndpoint [5,4,2,1] [4,3,2,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x62600 : directEndpoint [5,4,2,1,1,1,1,1] [4,4,3,2,1,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],0),([5,1,1,1,1,1,1,1],0),([5,4,2,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x3912,node4080x3912,node3344x3912,by simp⟩

theorem node41088x62600 : directEndpoint [8,6,2] [4,4,3,2,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2003216 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,4,3,2,1,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],-2),([8,6,2],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x62600,node41088x62600,by simp⟩

theorem node122822784x128205856 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,4,3,2,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],2),([8,6,2,1,1,1,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2003216,node2072704x2003216,by simp⟩

theorem pass128205856 : sourceCheck [6,5,4,4,3,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128205856]
  decide +kernel

theorem node60068x42120 : directEndpoint [3,3,2,2,2,2,1,1] [4,4,3,3,2] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x42120 : directEndpoint [8,3,2,2,1] [4,4,3,3,2] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1347856 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,4,3,3,2] = (2 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],-2),([8,3,2,2,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x42120,node54400x42120,by simp⟩

theorem node4052x2632 : directEndpoint [3,2,2,1,1,1,1,1] [4,3,3,2] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4080x2632 : directEndpoint [5,1,1,1,1,1,1,1] [4,3,3,2] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3344x2632 : directEndpoint [5,4,2,1] [4,3,3,2] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x42120 : directEndpoint [5,4,2,1,1,1,1,1] [4,4,3,3,2] = (4 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],0),([5,1,1,1,1,1,1,1],-3),([5,4,2,1],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x2632,node4080x2632,node3344x2632,by simp⟩

theorem node41088x42120 : directEndpoint [8,6,2] [4,4,3,3,2] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1347856 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,4,3,3,2] = (-2 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],4),([8,6,2],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x42120,node41088x42120,by simp⟩

theorem node122822784x86262816 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,4,3,3,2] = (4 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],2),([8,6,2,1,1,1,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1347856,node2072704x1347856,by simp⟩

theorem pass86262816 : sourceCheck [6,5,4,4,3,3,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x86262816]
  decide +kernel

theorem node60068x63624 : directEndpoint [3,3,2,2,2,2,1,1] [4,4,4,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x63624 : directEndpoint [8,3,2,2,1] [4,4,4,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2035984 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,4,4,1,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],0),([8,3,2,2,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x63624,node54400x63624,by simp⟩

theorem node4052x3976 : directEndpoint [3,2,2,1,1,1,1,1] [4,4,1,1,1,1] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4080x3976 : directEndpoint [5,1,1,1,1,1,1,1] [4,4,1,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3344x3976 : directEndpoint [5,4,2,1] [4,4,1,1,1,1] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x63624 : directEndpoint [5,4,2,1,1,1,1,1] [4,4,4,1,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],-5),([5,1,1,1,1,1,1,1],-2),([5,4,2,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x3976,node4080x3976,node3344x3976,by simp⟩

theorem node41088x63624 : directEndpoint [8,6,2] [4,4,4,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2035984 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,4,4,1,1,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],12),([8,6,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x63624,node41088x63624,by simp⟩

theorem node122822784x130303008 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,4,4,1,1,1,1] = (24 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],12),([8,6,2,1,1,1,1,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2035984,node2072704x2035984,by simp⟩

theorem pass130303008 : sourceCheck [6,5,4,4,4,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x130303008]
  decide +kernel

theorem node60068x43144 : directEndpoint [3,3,2,2,2,2,1,1] [4,4,4,2,2] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x43144 : directEndpoint [8,3,2,2,1] [4,4,4,2,2] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1380624 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,4,4,2,2] = (4 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],0),([8,3,2,2,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x43144,node54400x43144,by simp⟩

theorem node4052x2696 : directEndpoint [3,2,2,1,1,1,1,1] [4,4,2,2] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4080x2696 : directEndpoint [5,1,1,1,1,1,1,1] [4,4,2,2] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3344x2696 : directEndpoint [5,4,2,1] [4,4,2,2] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x43144 : directEndpoint [5,4,2,1,1,1,1,1] [4,4,4,2,2] = (4 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],-1),([5,1,1,1,1,1,1,1],-2),([5,4,2,1],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x2696,node4080x2696,node3344x2696,by simp⟩

theorem node41088x43144 : directEndpoint [8,6,2] [4,4,4,2,2] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1380624 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,4,4,2,2] = (-4 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],4),([8,6,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x43144,node41088x43144,by simp⟩

theorem node122822784x88359968 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,4,4,2,2] = (8 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],4),([8,6,2,1,1,1,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1380624,node2072704x1380624,by simp⟩

theorem pass88359968 : sourceCheck [6,5,4,4,4,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x88359968]
  decide +kernel

theorem node60068x51336 : directEndpoint [3,3,2,2,2,2,1,1] [4,4,4,3,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node54400x51336 : directEndpoint [8,3,2,2,1] [4,4,4,3,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1642768 : directEndpoint [8,3,2,2,2,2,1,1] [5,4,4,4,3,1] = (6 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],0),([8,3,2,2,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x51336,node54400x51336,by simp⟩

theorem node4052x3208 : directEndpoint [3,2,2,1,1,1,1,1] [4,4,3,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4080x3208 : directEndpoint [5,1,1,1,1,1,1,1] [4,4,3,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3344x3208 : directEndpoint [5,4,2,1] [4,4,3,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64784x51336 : directEndpoint [5,4,2,1,1,1,1,1] [4,4,4,3,1] = (6 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1,1],-2),([5,1,1,1,1,1,1,1],-2),([5,4,2,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4052x3208,node4080x3208,node3344x3208,by simp⟩

theorem node41088x51336 : directEndpoint [8,6,2] [4,4,4,3,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1642768 : directEndpoint [8,6,2,1,1,1,1,1] [5,4,4,4,3,1] = (-6 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1,1,1,1],6),([8,6,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64784x51336,node41088x51336,by simp⟩

theorem node122822784x105137184 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,4,4,4,3,1] = (12 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],6),([8,6,2,1,1,1,1,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1642768,node2072704x1642768,by simp⟩

theorem pass105137184 : sourceCheck [6,5,4,4,4,3,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x105137184]
  decide +kernel

theorem node1922176x2095632 : directEndpoint [8,3,2,2,2,2,1,1] [5,5,2,1,1,1,1,1,1,1,1,1] = (324 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2095632 : directEndpoint [8,6,2,1,1,1,1,1] [5,5,2,1,1,1,1,1,1,1,1,1] = (-324 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134120480 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,5,2,1,1,1,1,1,1,1,1,1] = (648 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],324),([8,6,2,1,1,1,1,1],-324)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2095632,node2072704x2095632,by simp⟩

theorem pass134120480 : sourceCheck [6,5,5,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134120480]
  decide +kernel

theorem node1922176x2075152 : directEndpoint [8,3,2,2,2,2,1,1] [5,5,2,2,2,1,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2075152 : directEndpoint [8,6,2,1,1,1,1,1] [5,5,2,2,2,1,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x132809760 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,5,2,2,2,1,1,1,1,1] = (24 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],12),([8,6,2,1,1,1,1,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2075152,node2072704x2075152,by simp⟩

theorem pass132809760 : sourceCheck [6,5,5,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132809760]
  decide +kernel

theorem node1922176x1747472 : directEndpoint [8,3,2,2,2,2,1,1] [5,5,2,2,2,2,2,1] = (20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1747472 : directEndpoint [8,6,2,1,1,1,1,1] [5,5,2,2,2,2,2,1] = (-20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x111838240 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,5,2,2,2,2,2,1] = (40 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],20),([8,6,2,1,1,1,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1747472,node2072704x1747472,by simp⟩

theorem pass111838240 : sourceCheck [6,5,5,2,2,2,2,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x111838240]
  decide +kernel

theorem node1922176x2089488 : directEndpoint [8,3,2,2,2,2,1,1] [5,5,4,1,1,1,1,1,1,1] = (-72 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2089488 : directEndpoint [8,6,2,1,1,1,1,1] [5,5,4,1,1,1,1,1,1,1] = (72 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x133727264 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,5,4,1,1,1,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-72),([8,6,2,1,1,1,1,1],72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2089488,node2072704x2089488,by simp⟩

theorem pass133727264 : sourceCheck [6,5,5,4,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133727264]
  decide +kernel

theorem node1922176x1712656 : directEndpoint [8,3,2,2,2,2,1,1] [5,5,4,4,2,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1712656 : directEndpoint [8,6,2,1,1,1,1,1] [5,5,4,4,2,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x109610016 : directEndpoint [8,6,4,3,2,2,1,1] [6,5,5,4,4,2,1] = (8 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],4),([8,6,2,1,1,1,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1712656,node2072704x1712656,by simp⟩

theorem pass109610016 : sourceCheck [6,5,5,4,4,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x109610016]
  decide +kernel

theorem node1922176x2096800 : directEndpoint [8,3,2,2,2,2,1,1] [6,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-44 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],-264),([8,3,2,1,1],220)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x32762,node29824x32762,by simp⟩

theorem node2072704x2096800 : directEndpoint [8,6,2,1,1,1,1,1] [6,2,2,1,1,1,1,1,1,1,1,1,1,1] = (44 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],220),([8,1,1,1,1,1,1,1],-264)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32762,node32640x32762,by simp⟩

theorem node122822784x134195232 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-88 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-44),([8,6,2,1,1,1,1,1],44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2096800,node2072704x2096800,by simp⟩

theorem pass134195232 : sourceCheck [6,6,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134195232]
  decide +kernel

theorem node1922176x2091680 : directEndpoint [8,3,2,2,2,2,1,1] [6,2,2,2,2,1,1,1,1,1,1,1] = (-36 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],72),([8,3,2,1,1],-108)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x32682,node29824x32682,by simp⟩

theorem node2072704x2091680 : directEndpoint [8,6,2,1,1,1,1,1] [6,2,2,2,2,1,1,1,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-108),([8,1,1,1,1,1,1,1],72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32682,node32640x32682,by simp⟩

theorem node122822784x133867552 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,2,2,2,2,1,1,1,1,1,1,1] = (-72 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-36),([8,6,2,1,1,1,1,1],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2091680,node2072704x2091680,by simp⟩

theorem pass133867552 : sourceCheck [6,6,2,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133867552]
  decide +kernel

theorem node1922176x2009760 : directEndpoint [8,3,2,2,2,2,1,1] [6,2,2,2,2,2,2,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],-40),([8,3,2,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x31402,node29824x31402,by simp⟩

theorem node2072704x2009760 : directEndpoint [8,6,2,1,1,1,1,1] [6,2,2,2,2,2,2,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-20),([8,1,1,1,1,1,1,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x31402,node32640x31402,by simp⟩

theorem node122822784x128624672 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,2,2,2,2,2,2,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-60),([8,6,2,1,1,1,1,1],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2009760,node2072704x2009760,by simp⟩

theorem pass128624672 : sourceCheck [6,6,2,2,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128624672]
  decide +kernel

theorem node1922176x2096928 : directEndpoint [8,3,2,2,2,2,1,1] [6,3,1,1,1,1,1,1,1,1,1,1,1,1] = (8030 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32400x32764 : directEndpoint [5,3,2,1,1,1,1,1] [3,1,1,1,1,1,1,1,1,1,1,1,1] = (7370 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32640x32764 : directEndpoint [8,1,1,1,1,1,1,1] [3,1,1,1,1,1,1,1,1,1,1,1,1] = (660 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2096928 : directEndpoint [8,6,2,1,1,1,1,1] [6,3,1,1,1,1,1,1,1,1,1,1,1,1] = (-8030 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],7370),([8,1,1,1,1,1,1,1],660)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32764,node32640x32764,by simp⟩

theorem node122822784x134203424 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,3,1,1,1,1,1,1,1,1,1,1,1,1] = (16060 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],8030),([8,6,2,1,1,1,1,1],-8030)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2096928,node2072704x2096928,by simp⟩

theorem pass134203424 : sourceCheck [6,6,3,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134203424]
  decide +kernel

theorem node32640x32724 : directEndpoint [8,1,1,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x32724 : directEndpoint [8,3,2,1,1] [3,2,2,1,1,1,1,1,1,1,1] = (-134 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2094368 : directEndpoint [8,3,2,2,2,2,1,1] [6,3,2,2,1,1,1,1,1,1,1,1] = (-146 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],-12),([8,3,2,1,1],-134)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x32724,node29824x32724,by simp⟩

theorem node32400x32724 : directEndpoint [5,3,2,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1] = (-134 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2094368 : directEndpoint [8,6,2,1,1,1,1,1] [6,3,2,2,1,1,1,1,1,1,1,1] = (146 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-134),([8,1,1,1,1,1,1,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32724,node32640x32724,by simp⟩

theorem node122822784x134039584 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,3,2,2,1,1,1,1,1,1,1,1] = (-292 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-146),([8,6,2,1,1,1,1,1],146)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2094368,node2072704x2094368,by simp⟩

theorem pass134039584 : sourceCheck [6,6,3,2,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134039584]
  decide +kernel

theorem node32640x32084 : directEndpoint [8,1,1,1,1,1,1,1] [3,2,2,2,2,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x32084 : directEndpoint [8,3,2,1,1] [3,2,2,2,2,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2053408 : directEndpoint [8,3,2,2,2,2,1,1] [6,3,2,2,2,2,1,1,1,1] = (-18 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],-12),([8,3,2,1,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x32084,node29824x32084,by simp⟩

theorem node32400x32084 : directEndpoint [5,3,2,1,1,1,1,1] [3,2,2,2,2,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2053408 : directEndpoint [8,6,2,1,1,1,1,1] [6,3,2,2,2,2,1,1,1,1] = (18 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-6),([8,1,1,1,1,1,1,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32084,node32640x32084,by simp⟩

theorem node122822784x131418144 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,3,2,2,2,2,1,1,1,1] = (-36 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-18),([8,6,2,1,1,1,1,1],18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2053408,node2072704x2053408,by simp⟩

theorem pass131418144 : sourceCheck [6,6,3,2,2,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131418144]
  decide +kernel

theorem node32640x21844 : directEndpoint [8,1,1,1,1,1,1,1] [3,2,2,2,2,2,2] = (20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x21844 : directEndpoint [8,3,2,1,1] [3,2,2,2,2,2,2] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1398048 : directEndpoint [8,3,2,2,2,2,1,1] [6,3,2,2,2,2,2,2] = (30 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],20),([8,3,2,1,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x21844,node29824x21844,by simp⟩

theorem node32400x21844 : directEndpoint [5,3,2,1,1,1,1,1] [3,2,2,2,2,2,2] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1398048 : directEndpoint [8,6,2,1,1,1,1,1] [6,3,2,2,2,2,2,2] = (-30 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],10),([8,1,1,1,1,1,1,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x21844,node32640x21844,by simp⟩

theorem node122822784x89475104 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,3,2,2,2,2,2,2] = (60 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],30),([8,6,2,1,1,1,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1398048,node2072704x1398048,by simp⟩

theorem pass89475104 : sourceCheck [6,6,3,2,2,2,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89475104]
  decide +kernel

theorem node32640x32740 : directEndpoint [8,1,1,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1,1] = (156 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x32740 : directEndpoint [8,3,2,1,1] [3,3,1,1,1,1,1,1,1,1,1] = (-148 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2095392 : directEndpoint [8,3,2,2,2,2,1,1] [6,3,3,1,1,1,1,1,1,1,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],156),([8,3,2,1,1],-148)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x32740,node29824x32740,by simp⟩

theorem node32400x32740 : directEndpoint [5,3,2,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1,1] = (-148 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2095392 : directEndpoint [8,6,2,1,1,1,1,1] [6,3,3,1,1,1,1,1,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-148),([8,1,1,1,1,1,1,1],156)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32740,node32640x32740,by simp⟩

theorem node122822784x134105120 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,3,3,1,1,1,1,1,1,1,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],8),([8,6,2,1,1,1,1,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2095392,node2072704x2095392,by simp⟩

theorem pass134105120 : sourceCheck [6,6,3,3,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134105120]
  decide +kernel

theorem node32640x32420 : directEndpoint [8,1,1,1,1,1,1,1] [3,3,2,2,1,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x32420 : directEndpoint [8,3,2,1,1] [3,3,2,2,1,1,1,1,1] = (16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2074912 : directEndpoint [8,3,2,2,2,2,1,1] [6,3,3,2,2,1,1,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],-12),([8,3,2,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x32420,node29824x32420,by simp⟩

theorem node32400x32420 : directEndpoint [5,3,2,1,1,1,1,1] [3,3,2,2,1,1,1,1,1] = (16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2074912 : directEndpoint [8,6,2,1,1,1,1,1] [6,3,3,2,2,1,1,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],16),([8,1,1,1,1,1,1,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32420,node32640x32420,by simp⟩

theorem node122822784x132794400 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,3,3,2,2,1,1,1,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],4),([8,6,2,1,1,1,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2074912,node2072704x2074912,by simp⟩

theorem pass132794400 : sourceCheck [6,6,3,3,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132794400]
  decide +kernel

theorem node32640x32548 : directEndpoint [8,1,1,1,1,1,1,1] [3,3,3,1,1,1,1,1,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x32548 : directEndpoint [8,3,2,1,1] [3,3,3,1,1,1,1,1,1] = (-25 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2083104 : directEndpoint [8,3,2,2,2,2,1,1] [6,3,3,3,1,1,1,1,1,1] = (5 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],30),([8,3,2,1,1],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x32548,node29824x32548,by simp⟩

theorem node32400x32548 : directEndpoint [5,3,2,1,1,1,1,1] [3,3,3,1,1,1,1,1,1] = (-25 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2083104 : directEndpoint [8,6,2,1,1,1,1,1] [6,3,3,3,1,1,1,1,1,1] = (-5 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-25),([8,1,1,1,1,1,1,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32548,node32640x32548,by simp⟩

theorem node122822784x133318688 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,3,3,3,1,1,1,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],5),([8,6,2,1,1,1,1,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2083104,node2072704x2083104,by simp⟩

theorem pass133318688 : sourceCheck [6,6,3,3,3,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133318688]
  decide +kernel

theorem node32640x29988 : directEndpoint [8,1,1,1,1,1,1,1] [3,3,3,2,2,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x29988 : directEndpoint [8,3,2,1,1] [3,3,3,2,2,1,1] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1919264 : directEndpoint [8,3,2,2,2,2,1,1] [6,3,3,3,2,2,1,1] = (1 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],6),([8,3,2,1,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x29988,node29824x29988,by simp⟩

theorem node32400x29988 : directEndpoint [5,3,2,1,1,1,1,1] [3,3,3,2,2,1,1] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1919264 : directEndpoint [8,6,2,1,1,1,1,1] [6,3,3,3,2,2,1,1] = (-1 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-5),([8,1,1,1,1,1,1,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x29988,node32640x29988,by simp⟩

theorem node122822784x122832928 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,3,3,3,2,2,1,1] = (2 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],1),([8,6,2,1,1,1,1,1],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1919264,node2072704x1919264,by simp⟩

theorem pass122832928 : sourceCheck [6,6,3,3,3,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x122832928]
  decide +kernel

theorem node32640x31012 : directEndpoint [8,1,1,1,1,1,1,1] [3,3,3,3,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x31012 : directEndpoint [8,3,2,1,1] [3,3,3,3,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1984800 : directEndpoint [8,3,2,2,2,2,1,1] [6,3,3,3,3,1,1,1] = (2 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],12),([8,3,2,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x31012,node29824x31012,by simp⟩

theorem node32400x31012 : directEndpoint [5,3,2,1,1,1,1,1] [3,3,3,3,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1984800 : directEndpoint [8,6,2,1,1,1,1,1] [6,3,3,3,3,1,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-10),([8,1,1,1,1,1,1,1],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x31012,node32640x31012,by simp⟩

theorem node122822784x127027232 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,3,3,3,3,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],2),([8,6,2,1,1,1,1,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1984800,node2072704x1984800,by simp⟩

theorem pass127027232 : sourceCheck [6,6,3,3,3,3,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x127027232]
  decide +kernel

theorem node32640x18724 : directEndpoint [8,1,1,1,1,1,1,1] [3,3,3,3,3] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x18724 : directEndpoint [8,3,2,1,1] [3,3,3,3,3] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x1198368 : directEndpoint [8,3,2,2,2,2,1,1] [6,3,3,3,3,3] = (-1 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],-6),([8,3,2,1,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x18724,node29824x18724,by simp⟩

theorem node32400x18724 : directEndpoint [5,3,2,1,1,1,1,1] [3,3,3,3,3] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x1198368 : directEndpoint [8,6,2,1,1,1,1,1] [6,3,3,3,3,3] = (1 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],5),([8,1,1,1,1,1,1,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x18724,node32640x18724,by simp⟩

theorem node122822784x76695584 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,3,3,3,3,3] = (-2 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-1),([8,6,2,1,1,1,1,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x1198368,node2072704x1198368,by simp⟩

theorem pass76695584 : sourceCheck [6,6,3,3,3,3,3] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x76695584]
  decide +kernel

theorem node32640x32744 : directEndpoint [8,1,1,1,1,1,1,1] [4,2,1,1,1,1,1,1,1,1,1] = (-96 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x32744 : directEndpoint [8,3,2,1,1] [4,2,1,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2095648 : directEndpoint [8,3,2,2,2,2,1,1] [6,4,2,1,1,1,1,1,1,1,1,1] = (-208 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],-96),([8,3,2,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x32744,node29824x32744,by simp⟩

theorem node32400x32744 : directEndpoint [5,3,2,1,1,1,1,1] [4,2,1,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2095648 : directEndpoint [8,6,2,1,1,1,1,1] [6,4,2,1,1,1,1,1,1,1,1,1] = (208 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],-112),([8,1,1,1,1,1,1,1],-96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32744,node32640x32744,by simp⟩

theorem node122822784x134121504 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,4,2,1,1,1,1,1,1,1,1,1] = (-416 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],-208),([8,6,2,1,1,1,1,1],208)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2095648,node2072704x2095648,by simp⟩

theorem pass134121504 : sourceCheck [6,6,4,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134121504]
  decide +kernel

theorem node32640x32424 : directEndpoint [8,1,1,1,1,1,1,1] [4,2,2,2,1,1,1,1,1] = (16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x32424 : directEndpoint [8,3,2,1,1] [4,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2075168 : directEndpoint [8,3,2,2,2,2,1,1] [6,4,2,2,2,1,1,1,1,1] = (24 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],16),([8,3,2,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x32424,node29824x32424,by simp⟩

theorem node32400x32424 : directEndpoint [5,3,2,1,1,1,1,1] [4,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2075168 : directEndpoint [8,6,2,1,1,1,1,1] [6,4,2,2,2,1,1,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],8),([8,1,1,1,1,1,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32424,node32640x32424,by simp⟩

theorem node122822784x132810784 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,4,2,2,2,1,1,1,1,1] = (48 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],24),([8,6,2,1,1,1,1,1],-24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2075168,node2072704x2075168,by simp⟩

theorem pass132810784 : sourceCheck [6,6,4,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132810784]
  decide +kernel

theorem node32640x32584 : directEndpoint [8,1,1,1,1,1,1,1] [4,3,2,1,1,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29824x32584 : directEndpoint [8,3,2,1,1] [4,3,2,1,1,1,1,1,1] = (26 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1922176x2085408 : directEndpoint [8,3,2,2,2,2,1,1] [6,4,3,2,1,1,1,1,1,1] = (14 : ℤ) := by
  refine certified_endpoint [([8,1,1,1,1,1,1,1],-12),([8,3,2,1,1],26)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32640x32584,node29824x32584,by simp⟩

theorem node32400x32584 : directEndpoint [5,3,2,1,1,1,1,1] [4,3,2,1,1,1,1,1,1] = (26 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2072704x2085408 : directEndpoint [8,6,2,1,1,1,1,1] [6,4,3,2,1,1,1,1,1,1] = (-14 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1,1],26),([8,1,1,1,1,1,1,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32400x32584,node32640x32584,by simp⟩

theorem node122822784x133466144 : directEndpoint [8,6,4,3,2,2,1,1] [6,6,4,3,2,1,1,1,1,1,1] = (28 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],14),([8,6,2,1,1,1,1,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2085408,node2072704x2085408,by simp⟩

theorem pass133466144 : sourceCheck [6,6,4,3,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133466144]
  decide +kernel


def rows78 : List (List ℕ) := [[6,4,4,4,3,3,2,1],[6,4,4,4,3,3,3],[6,4,4,4,4,1,1,1,1,1],[6,4,4,4,4,2,1,1,1],[6,4,4,4,4,2,2,1],[6,4,4,4,4,3,1,1],[6,4,4,4,4,3,2],[6,4,4,4,4,4,1],[6,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[6,5,2,2,2,1,1,1,1,1,1,1,1,1,1],[6,5,2,2,2,2,1,1,1,1,1,1,1,1],[6,5,2,2,2,2,2,1,1,1,1,1,1],[6,5,2,2,2,2,2,2,1,1,1,1],[6,5,2,2,2,2,2,2,2,1,1]]
theorem src78 : rows78.all sourceCheck = true := by
  simp only [rows78,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass76685856,by decide +kernel,pass128066080,by decide +kernel,by decide +kernel,pass86123040,by decide +kernel,by decide +kernel,pass134214688,by decide +kernel,pass134173728,by decide +kernel,pass133518368,by decide +kernel,by decide +kernel⟩
theorem norm78 : (rows78.map (sourceTerm 27 X)).sum = (119703337597244104704000000 : ℤ) := by decide +kernel
theorem pos78 : (rows78.map (finiteEnergyTerm 27 X true)).sum = (691654023381955760900272104173568000 : ℤ) := by decide +kernel
theorem neg78 : (rows78.map (finiteEnergyTerm 27 X false)).sum = (691463735958352664049326629613568000 : ℤ) := by decide +kernel

def rows79 : List (List ℕ) := [[6,5,2,2,2,2,2,2,2,2],[6,5,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,5,3,2,1,1,1,1,1,1,1,1,1,1,1],[6,5,3,2,2,1,1,1,1,1,1,1,1,1],[6,5,3,2,2,2,1,1,1,1,1,1,1],[6,5,3,2,2,2,2,1,1,1,1,1],[6,5,3,2,2,2,2,2,1,1,1],[6,5,3,2,2,2,2,2,2,1],[6,5,3,3,1,1,1,1,1,1,1,1,1,1],[6,5,3,3,2,1,1,1,1,1,1,1,1],[6,5,3,3,2,2,1,1,1,1,1,1],[6,5,3,3,2,2,2,1,1,1,1],[6,5,3,3,2,2,2,2,1,1],[6,5,3,3,2,2,2,2,2],[6,5,3,3,3,1,1,1,1,1,1,1],[6,5,3,3,3,2,1,1,1,1,1]]
theorem src79 : rows79.all sourceCheck = true := by
  simp only [rows79,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,pass134194208,by decide +kernel,pass133866528,by decide +kernel,pass128623648,by decide +kernel,by decide +kernel,pass134030368,by decide +kernel,pass131408928,by decide +kernel,pass89465888,by decide +kernel,pass132719648⟩
theorem norm79 : (rows79.map (sourceTerm 27 X)).sum = (30593604888374117990400000 : ℤ) := by decide +kernel
theorem pos79 : (rows79.map (finiteEnergyTerm 27 X true)).sum = (25683458340000190830849036288000 : ℤ) := by decide +kernel
theorem neg79 : (rows79.map (finiteEnergyTerm 27 X false)).sum = (23430401456737358172407205888000 : ℤ) := by decide +kernel

def rows80 : List (List ℕ) := [[6,5,3,3,3,2,2,1,1,1],[6,5,3,3,3,2,2,2,1],[6,5,3,3,3,3,1,1,1,1],[6,5,3,3,3,3,2,1,1],[6,5,3,3,3,3,2,2],[6,5,3,3,3,3,3,1],[6,5,4,1,1,1,1,1,1,1,1,1,1,1,1],[6,5,4,2,1,1,1,1,1,1,1,1,1,1],[6,5,4,2,2,1,1,1,1,1,1,1,1],[6,5,4,2,2,2,1,1,1,1,1,1],[6,5,4,2,2,2,2,1,1,1,1],[6,5,4,2,2,2,2,2,1,1],[6,5,4,2,2,2,2,2,2],[6,5,4,3,1,1,1,1,1,1,1,1,1],[6,5,4,3,2,1,1,1,1,1,1,1],[6,5,4,3,2,2,1,1,1,1,1]]
theorem src80 : rows80.all sourceCheck = true := by
  simp only [rows80,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass111748128,by decide +kernel,pass122233888,by decide +kernel,by decide +kernel,pass134202400,by decide +kernel,pass134038560,by decide +kernel,pass131417120,by decide +kernel,pass89474080,pass134104096,by decide +kernel,pass132793376⟩
theorem norm80 : (rows80.map (sourceTerm 27 X)).sum = (107546256723859311181824000 : ℤ) := by decide +kernel
theorem pos80 : (rows80.map (finiteEnergyTerm 27 X true)).sum = (4756779134775920709404249702400000 : ℤ) := by decide +kernel
theorem neg80 : (rows80.map (finiteEnergyTerm 27 X false)).sum = (4761144656517249466450389909504000 : ℤ) := by decide +kernel

def rows81 : List (List ℕ) := [[6,5,4,3,2,2,2,1,1,1],[6,5,4,3,2,2,2,2,1],[6,5,4,3,3,1,1,1,1,1,1],[6,5,4,3,3,2,1,1,1,1],[6,5,4,3,3,2,2,1,1],[6,5,4,3,3,2,2,2],[6,5,4,3,3,3,1,1,1],[6,5,4,3,3,3,2,1],[6,5,4,3,3,3,3],[6,5,4,4,1,1,1,1,1,1,1,1],[6,5,4,4,2,1,1,1,1,1,1],[6,5,4,4,2,2,1,1,1,1],[6,5,4,4,2,2,2,1,1],[6,5,4,4,2,2,2,2],[6,5,4,4,3,1,1,1,1,1],[6,5,4,4,3,2,1,1,1]]
theorem src81 : rows81.all sourceCheck = true := by
  simp only [rows81,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass111821856,pass133317664,by decide +kernel,pass122831904,by decide +kernel,pass127026208,by decide +kernel,pass76694560,by decide +kernel,pass133448736,by decide +kernel,pass122962976,by decide +kernel,by decide +kernel,pass128205856⟩
theorem norm81 : (rows81.map (sourceTerm 27 X)).sum = (53016023327268365844480000 : ℤ) := by decide +kernel
theorem pos81 : (rows81.map (finiteEnergyTerm 27 X true)).sum = (409755315042496118570434560000 : ℤ) := by decide +kernel
theorem neg81 : (rows81.map (finiteEnergyTerm 27 X false)).sum = (422040917253282948249108480000 : ℤ) := by decide +kernel

def rows82 : List (List ℕ) := [[6,5,4,4,3,2,2,1],[6,5,4,4,3,3,1,1],[6,5,4,4,3,3,2],[6,5,4,4,4,1,1,1,1],[6,5,4,4,4,2,1,1],[6,5,4,4,4,2,2],[6,5,4,4,4,3,1],[6,5,4,4,4,4],[6,5,5,1,1,1,1,1,1,1,1,1,1,1],[6,5,5,2,1,1,1,1,1,1,1,1,1],[6,5,5,2,2,1,1,1,1,1,1,1],[6,5,5,2,2,2,1,1,1,1,1],[6,5,5,2,2,2,2,1,1,1],[6,5,5,2,2,2,2,2,1],[6,5,5,3,1,1,1,1,1,1,1,1],[6,5,5,3,2,1,1,1,1,1,1]]
theorem src82 : rows82.all sourceCheck = true := by
  simp only [rows82,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,pass86262816,pass130303008,by decide +kernel,pass88359968,pass105137184,by decide +kernel,by decide +kernel,pass134120480,by decide +kernel,pass132809760,by decide +kernel,pass111838240,by decide +kernel,by decide +kernel⟩
theorem norm82 : (rows82.map (sourceTerm 27 X)).sum = (120411307679229396910080000 : ℤ) := by decide +kernel
theorem pos82 : (rows82.map (finiteEnergyTerm 27 X true)).sum = (9705665609962092281945161728000 : ℤ) := by decide +kernel
theorem neg82 : (rows82.map (finiteEnergyTerm 27 X false)).sum = (9087431322668180888470192128000 : ℤ) := by decide +kernel

def rows83 : List (List ℕ) := [[6,5,5,3,2,2,1,1,1,1],[6,5,5,3,2,2,2,1,1],[6,5,5,3,2,2,2,2],[6,5,5,3,3,1,1,1,1,1],[6,5,5,3,3,2,1,1,1],[6,5,5,3,3,2,2,1],[6,5,5,3,3,3,1,1],[6,5,5,3,3,3,2],[6,5,5,4,1,1,1,1,1,1,1],[6,5,5,4,2,1,1,1,1,1],[6,5,5,4,2,2,1,1,1],[6,5,5,4,2,2,2,1],[6,5,5,4,3,1,1,1,1],[6,5,5,4,3,2,1,1],[6,5,5,4,3,2,2],[6,5,5,4,3,3,1]]
theorem src83 : rows83.all sourceCheck = true := by
  simp only [rows83,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass133727264,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm83 : (rows83.map (sourceTerm 27 X)).sum = (37333266687148635979776000 : ℤ) := by decide +kernel
theorem pos83 : (rows83.map (finiteEnergyTerm 27 X true)).sum = (798612327428570912615694336000 : ℤ) := by decide +kernel
theorem neg83 : (rows83.map (finiteEnergyTerm 27 X false)).sum = (778303030350762054642696192000 : ℤ) := by decide +kernel

def rows84 : List (List ℕ) := [[6,5,5,4,4,1,1,1],[6,5,5,4,4,2,1],[6,5,5,4,4,3],[6,5,5,5,1,1,1,1,1,1],[6,5,5,5,2,1,1,1,1],[6,5,5,5,2,2,1,1],[6,5,5,5,2,2,2],[6,5,5,5,3,1,1,1],[6,5,5,5,3,2,1],[6,5,5,5,3,3],[6,5,5,5,4,1,1],[6,5,5,5,4,2],[6,5,5,5,5,1],[6,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,6,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,6,2,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src84 : rows84.all sourceCheck = true := by
  simp only [rows84,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass109610016,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass134195232⟩
theorem norm84 : (rows84.map (sourceTerm 27 X)).sum = (54163834958394729824256000 : ℤ) := by decide +kernel
theorem pos84 : (rows84.map (finiteEnergyTerm 27 X true)).sum = (212597133718120996651160917635072000 : ℤ) := by decide +kernel
theorem neg84 : (rows84.map (finiteEnergyTerm 27 X false)).sum = (212608916085658329103452501307392000 : ℤ) := by decide +kernel

def rows85 : List (List ℕ) := [[6,6,2,2,2,1,1,1,1,1,1,1,1,1],[6,6,2,2,2,2,1,1,1,1,1,1,1],[6,6,2,2,2,2,2,1,1,1,1,1],[6,6,2,2,2,2,2,2,1,1,1],[6,6,2,2,2,2,2,2,2,1],[6,6,3,1,1,1,1,1,1,1,1,1,1,1,1],[6,6,3,2,1,1,1,1,1,1,1,1,1,1],[6,6,3,2,2,1,1,1,1,1,1,1,1],[6,6,3,2,2,2,1,1,1,1,1,1],[6,6,3,2,2,2,2,1,1,1,1],[6,6,3,2,2,2,2,2,1,1],[6,6,3,2,2,2,2,2,2],[6,6,3,3,1,1,1,1,1,1,1,1,1],[6,6,3,3,2,1,1,1,1,1,1,1],[6,6,3,3,2,2,1,1,1,1,1],[6,6,3,3,2,2,2,1,1,1]]
theorem src85 : rows85.all sourceCheck = true := by
  simp only [rows85,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass133867552,by decide +kernel,pass128624672,by decide +kernel,pass134203424,by decide +kernel,pass134039584,by decide +kernel,pass131418144,by decide +kernel,pass89475104,pass134105120,by decide +kernel,pass132794400,by decide +kernel⟩
theorem norm85 : (rows85.map (sourceTerm 27 X)).sum = (60345537415196531097600000 : ℤ) := by decide +kernel
theorem pos85 : (rows85.map (finiteEnergyTerm 27 X true)).sum = (7437229771775948538573579079680000 : ℤ) := by decide +kernel
theorem neg85 : (rows85.map (finiteEnergyTerm 27 X false)).sum = (7465733040701772985331141038080000 : ℤ) := by decide +kernel

def rows86 : List (List ℕ) := [[6,6,3,3,2,2,2,2,1],[6,6,3,3,3,1,1,1,1,1,1],[6,6,3,3,3,2,1,1,1,1],[6,6,3,3,3,2,2,1,1],[6,6,3,3,3,2,2,2],[6,6,3,3,3,3,1,1,1],[6,6,3,3,3,3,2,1],[6,6,3,3,3,3,3],[6,6,4,1,1,1,1,1,1,1,1,1,1,1],[6,6,4,2,1,1,1,1,1,1,1,1,1],[6,6,4,2,2,1,1,1,1,1,1,1],[6,6,4,2,2,2,1,1,1,1,1],[6,6,4,2,2,2,2,1,1,1],[6,6,4,2,2,2,2,2,1],[6,6,4,3,1,1,1,1,1,1,1,1],[6,6,4,3,2,1,1,1,1,1,1]]
theorem src86 : rows86.all sourceCheck = true := by
  simp only [rows86,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass133318688,by decide +kernel,pass122832928,by decide +kernel,pass127027232,by decide +kernel,pass76695584,by decide +kernel,pass134121504,by decide +kernel,pass132810784,by decide +kernel,by decide +kernel,by decide +kernel,pass133466144⟩
theorem norm86 : (rows86.map (sourceTerm 27 X)).sum = (31591609000178824396800000 : ℤ) := by decide +kernel
theorem pos86 : (rows86.map (finiteEnergyTerm 27 X true)).sum = (1679288787086010540729569280000 : ℤ) := by decide +kernel
theorem neg86 : (rows86.map (finiteEnergyTerm 27 X false)).sum = (1835943620980444883153326080000 : ℤ) := by decide +kernel

#print axioms neg86
end
end KiwiLean.S0047.FiniteAtlas27
