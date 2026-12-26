import KiwiLean.S0047.FiniteAtlas27Source6
namespace KiwiLean.S0047.FiniteAtlas27
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node15018x16380 : directEndpoint [2,2,2,2,2,2,1,1] [3,1,1,1,1,1,1,1,1,1,1,1] = (110 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x16380 : directEndpoint [3,3,3,1,1,1,1,1] [3,1,1,1,1,1,1,1,1,1,1,1] = (539 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10532x16380 : directEndpoint [3,3,3,3,2] [3,1,1,1,1,1,1,1,1,1,1,1] = (-330 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x262088 : directEndpoint [3,3,3,3,2,2,1,1] [4,3,1,1,1,1,1,1,1,1,1,1,1] = (99 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],110),([3,3,3,1,1,1,1,1],539),([3,3,3,3,2],-330)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16380,node16164x16380,node10532x16380,by simp⟩

theorem node240272x262088 : directEndpoint [5,3,2,2,2,2,1,1] [4,3,1,1,1,1,1,1,1,1,1,1,1] = (-2420 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16272x16380 : directEndpoint [5,3,1,1,1,1,1,1] [3,1,1,1,1,1,1,1,1,1,1,1] = (1540 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node12560x16380 : directEndpoint [5,4,4,1] [3,1,1,1,1,1,1,1,1,1,1,1] = (-1155 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x262088 : directEndpoint [5,4,4,1,1,1,1,1] [4,3,1,1,1,1,1,1,1,1,1,1,1] = (154 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],539),([5,3,1,1,1,1,1,1],1540),([5,4,4,1],-1155)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16380,node16272x16380,node12560x16380,by simp⟩

theorem node168208x262088 : directEndpoint [5,4,4,3,2] [4,3,1,1,1,1,1,1,1,1,1,1,1] = (55 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x4193416 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,3,1,1,1,1,1,1,1,1,1,1,1] = (-2112 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],99),([5,3,2,2,2,2,1,1],-2420),([5,4,4,1,1,1,1,1],154),([5,4,4,3,2],55)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x262088,node240272x262088,node258320x262088,node168208x262088,by simp⟩

theorem node205328x262088 : directEndpoint [5,5,4,3,1] [4,3,1,1,1,1,1,1,1,1,1,1,1] = (-55 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x262088 : directEndpoint [8,3,3,3,1] [4,3,1,1,1,1,1,1,1,1,1,1,1] = (-154 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x262088 : directEndpoint [8,6,2,1,1] [4,3,1,1,1,1,1,1,1,1,1,1,1] = (2420 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x262088 : directEndpoint [8,6,4] [4,3,1,1,1,1,1,1,1,1,1,1,1] = (-99 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4193416 : directEndpoint [8,6,4,3,1] [4,4,3,1,1,1,1,1,1,1,1,1,1,1] = (-2112 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-55),([8,3,3,3,1],-154),([8,6,2,1,1],2420),([8,6,4],-99)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x262088,node205952x262088,node237696x262088,node139392x262088,by simp⟩

theorem node122822784x134189328 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,3,1,1,1,1,1,1,1,1,1,1,1] = (4224 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-2112),([8,6,4,3,1],-2112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4193416,node3285120x4193416,by simp⟩

theorem pass134189328 : sourceCheck [5,4,4,3,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134189328]
  decide +kernel

theorem node15018x16340 : directEndpoint [2,2,2,2,2,2,1,1] [3,2,2,1,1,1,1,1,1,1] = (26 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2036x2042 : directEndpoint [3,2,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1] = (35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1828x2042 : directEndpoint [3,3,3,1,1] [2,2,1,1,1,1,1,1,1] = (16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x16340 : directEndpoint [3,3,3,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1] = (7 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],26),([3,2,1,1,1,1,1,1],35),([3,3,3,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x2042,node2036x2042,node1828x2042,by simp⟩

theorem node10532x16340 : directEndpoint [3,3,3,3,2] [3,2,2,1,1,1,1,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x261448 : directEndpoint [3,3,3,3,2,2,1,1] [4,3,2,2,1,1,1,1,1,1,1] = (-13 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],26),([3,3,3,1,1,1,1,1],7),([3,3,3,3,2],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16340,node16164x16340,node10532x16340,by simp⟩

theorem node16272x16340 : directEndpoint [5,3,1,1,1,1,1,1] [3,2,2,1,1,1,1,1,1,1] = (-56 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x16340 : directEndpoint [5,3,2,2,2] [3,2,2,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x261448 : directEndpoint [5,3,2,2,2,2,1,1] [4,3,2,2,1,1,1,1,1,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],26),([5,3,1,1,1,1,1,1],-56),([5,3,2,2,2],-42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16340,node16272x16340,node10896x16340,by simp⟩

theorem node12560x16340 : directEndpoint [5,4,4,1] [3,2,2,1,1,1,1,1,1,1] = (21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x261448 : directEndpoint [5,4,4,1,1,1,1,1] [4,3,2,2,1,1,1,1,1,1,1] = (42 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],7),([5,3,1,1,1,1,1,1],-56),([5,4,4,1],21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16340,node16272x16340,node12560x16340,by simp⟩

theorem node168208x261448 : directEndpoint [5,4,4,3,2] [4,3,2,2,1,1,1,1,1,1,1] = (-57 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],6),([5,3,2,2,2],-42),([5,4,4,1],21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16340,node10896x16340,node12560x16340,by simp⟩

theorem node3838224x4183176 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,3,2,2,1,1,1,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-13),([5,3,2,2,2,2,1,1],-12),([5,4,4,1,1,1,1,1],42),([5,4,4,3,2],-57)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x261448,node240272x261448,node258320x261448,node168208x261448,by simp⟩

theorem node12872x16340 : directEndpoint [4,3,3,3,1] [3,2,2,1,1,1,1,1,1,1] = (21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14864x16340 : directEndpoint [5,5,2,1,1] [3,2,2,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8720x16340 : directEndpoint [5,5,4] [3,2,2,1,1,1,1,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205328x261448 : directEndpoint [5,5,4,3,1] [4,3,2,2,1,1,1,1,1,1,1] = (57 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],21),([5,5,2,1,1],-42),([5,5,4],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x16340,node14864x16340,node8720x16340,by simp⟩

theorem node205952x261448 : directEndpoint [8,3,3,3,1] [4,3,2,2,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x261448 : directEndpoint [8,6,2,1,1] [4,3,2,2,1,1,1,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x261448 : directEndpoint [8,6,4] [4,3,2,2,1,1,1,1,1,1,1] = (13 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4183176 : directEndpoint [8,6,4,3,1] [4,4,3,2,2,1,1,1,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],57),([8,3,3,3,1],-42),([8,6,2,1,1],12),([8,6,4],13)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x261448,node205952x261448,node237696x261448,node139392x261448,by simp⟩

theorem node122822784x133861648 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,3,2,2,1,1,1,1,1,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-40),([8,6,4,3,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4183176,node3285120x4183176,by simp⟩

theorem pass133861648 : sourceCheck [5,4,4,3,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133861648]
  decide +kernel

theorem node15018x15700 : directEndpoint [2,2,2,2,2,2,1,1] [3,2,2,2,2,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2036x1962 : directEndpoint [3,2,1,1,1,1,1,1] [2,2,2,2,1,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1828x1962 : directEndpoint [3,3,3,1,1] [2,2,2,2,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x15700 : directEndpoint [3,3,3,1,1,1,1,1] [3,2,2,2,2,1,1,1] = (3 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],6),([3,2,1,1,1,1,1,1],-1),([3,3,3,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x1962,node2036x1962,node1828x1962,by simp⟩

theorem node10532x15700 : directEndpoint [3,3,3,3,2] [3,2,2,2,2,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x251208 : directEndpoint [3,3,3,3,2,2,1,1] [4,3,2,2,2,2,1,1,1] = (3 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],6),([3,3,3,1,1,1,1,1],3),([3,3,3,3,2],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15700,node16164x15700,node10532x15700,by simp⟩

theorem node16272x15700 : directEndpoint [5,3,1,1,1,1,1,1] [3,2,2,2,2,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x15700 : directEndpoint [5,3,2,2,2] [3,2,2,2,2,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x251208 : directEndpoint [5,3,2,2,2,2,1,1] [4,3,2,2,2,2,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],6),([5,3,1,1,1,1,1,1],-4),([5,3,2,2,2],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15700,node16272x15700,node10896x15700,by simp⟩

theorem node12560x15700 : directEndpoint [5,4,4,1] [3,2,2,2,2,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x251208 : directEndpoint [5,4,4,1,1,1,1,1] [4,3,2,2,2,2,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],3),([5,3,1,1,1,1,1,1],-4),([5,4,4,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x15700,node16272x15700,node12560x15700,by simp⟩

theorem node168208x251208 : directEndpoint [5,4,4,3,2] [4,3,2,2,2,2,1,1,1] = (7 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],6),([5,3,2,2,2],-2),([5,4,4,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x15700,node10896x15700,node12560x15700,by simp⟩

theorem node3838224x4019336 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,3,2,2,2,2,1,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],3),([5,3,2,2,2,2,1,1],-4),([5,4,4,1,1,1,1,1],10),([5,4,4,3,2],7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x251208,node240272x251208,node258320x251208,node168208x251208,by simp⟩

theorem node12872x15700 : directEndpoint [4,3,3,3,1] [3,2,2,2,2,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14864x15700 : directEndpoint [5,5,2,1,1] [3,2,2,2,2,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8720x15700 : directEndpoint [5,5,4] [3,2,2,2,2,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205328x251208 : directEndpoint [5,5,4,3,1] [4,3,2,2,2,2,1,1,1] = (-7 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],-3),([5,5,2,1,1],-2),([5,5,4],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x15700,node14864x15700,node8720x15700,by simp⟩

theorem node205952x251208 : directEndpoint [8,3,3,3,1] [4,3,2,2,2,2,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x251208 : directEndpoint [8,6,2,1,1] [4,3,2,2,2,2,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x251208 : directEndpoint [8,6,4] [4,3,2,2,2,2,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4019336 : directEndpoint [8,6,4,3,1] [4,4,3,2,2,2,2,1,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-7),([8,3,3,3,1],-10),([8,6,2,1,1],4),([8,6,4],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x251208,node205952x251208,node237696x251208,node139392x251208,by simp⟩

theorem node122822784x128618768 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,3,2,2,2,2,1,1,1] = (-32 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],16),([8,6,4,3,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4019336,node3285120x4019336,by simp⟩

theorem pass128618768 : sourceCheck [5,4,4,3,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x128618768]
  decide +kernel

theorem node15018x16356 : directEndpoint [2,2,2,2,2,2,1,1] [3,3,1,1,1,1,1,1,1,1] = (29 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2026x2044 : directEndpoint [2,2,2,1,1,1,1,1] [3,1,1,1,1,1,1,1,1] = (29 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2036x2044 : directEndpoint [3,2,1,1,1,1,1,1] [3,1,1,1,1,1,1,1,1] = (63 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1828x2044 : directEndpoint [3,3,3,1,1] [3,1,1,1,1,1,1,1,1] = (-36 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x16356 : directEndpoint [3,3,3,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],29),([3,2,1,1,1,1,1,1],63),([3,3,3,1,1],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x2044,node2036x2044,node1828x2044,by simp⟩

theorem node10532x16356 : directEndpoint [3,3,3,3,2] [3,3,1,1,1,1,1,1,1,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x261704 : directEndpoint [3,3,3,3,2,2,1,1] [4,3,3,1,1,1,1,1,1,1,1] = (-69 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],29),([3,3,3,1,1,1,1,1],-70),([3,3,3,3,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16356,node16164x16356,node10532x16356,by simp⟩

theorem node16272x16356 : directEndpoint [5,3,1,1,1,1,1,1] [3,3,1,1,1,1,1,1,1,1] = (28 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x16356 : directEndpoint [5,3,2,2,2] [3,3,1,1,1,1,1,1,1,1] = (91 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x261704 : directEndpoint [5,3,2,2,2,2,1,1] [4,3,3,1,1,1,1,1,1,1,1] = (34 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],29),([5,3,1,1,1,1,1,1],28),([5,3,2,2,2],91)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16356,node16272x16356,node10896x16356,by simp⟩

theorem node12560x16356 : directEndpoint [5,4,4,1] [3,3,1,1,1,1,1,1,1,1] = (42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x261704 : directEndpoint [5,4,4,1,1,1,1,1] [4,3,3,1,1,1,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],-70),([5,3,1,1,1,1,1,1],28),([5,4,4,1],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16356,node16272x16356,node12560x16356,by simp⟩

theorem node168208x261704 : directEndpoint [5,4,4,3,2] [4,3,3,1,1,1,1,1,1,1,1] = (79 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],30),([5,3,2,2,2],91),([5,4,4,1],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16356,node10896x16356,node12560x16356,by simp⟩

theorem node3838224x4187272 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,3,3,1,1,1,1,1,1,1,1] = (-96 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-69),([5,3,2,2,2,2,1,1],34),([5,4,4,1,1,1,1,1],-140),([5,4,4,3,2],79)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x261704,node240272x261704,node258320x261704,node168208x261704,by simp⟩

theorem node12872x16356 : directEndpoint [4,3,3,3,1] [3,3,1,1,1,1,1,1,1,1] = (42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14864x16356 : directEndpoint [5,5,2,1,1] [3,3,1,1,1,1,1,1,1,1] = (91 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8720x16356 : directEndpoint [5,5,4] [3,3,1,1,1,1,1,1,1,1] = (30 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205328x261704 : directEndpoint [5,5,4,3,1] [4,3,3,1,1,1,1,1,1,1,1] = (-79 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],42),([5,5,2,1,1],91),([5,5,4],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x16356,node14864x16356,node8720x16356,by simp⟩

theorem node205952x261704 : directEndpoint [8,3,3,3,1] [4,3,3,1,1,1,1,1,1,1,1] = (140 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x261704 : directEndpoint [8,6,2,1,1] [4,3,3,1,1,1,1,1,1,1,1] = (-34 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x261704 : directEndpoint [8,6,4] [4,3,3,1,1,1,1,1,1,1,1] = (69 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4187272 : directEndpoint [8,6,4,3,1] [4,4,3,3,1,1,1,1,1,1,1,1] = (-96 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-79),([8,3,3,3,1],140),([8,6,2,1,1],-34),([8,6,4],69)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x261704,node205952x261704,node237696x261704,node139392x261704,by simp⟩

theorem node122822784x133992720 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,3,3,1,1,1,1,1,1,1,1] = (192 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-96),([8,6,4,3,1],-96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4187272,node3285120x4187272,by simp⟩

theorem pass133992720 : sourceCheck [5,4,4,3,3,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133992720]
  decide +kernel

theorem node15018x16036 : directEndpoint [2,2,2,2,2,2,1,1] [3,3,2,2,1,1,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2026x2004 : directEndpoint [2,2,2,1,1,1,1,1] [3,2,2,1,1,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2036x2004 : directEndpoint [3,2,1,1,1,1,1,1] [3,2,2,1,1,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1828x2004 : directEndpoint [3,3,3,1,1] [3,2,2,1,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x16036 : directEndpoint [3,3,3,1,1,1,1,1] [3,3,2,2,1,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],5),([3,2,1,1,1,1,1,1],-1),([3,3,3,1,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x2004,node2036x2004,node1828x2004,by simp⟩

theorem node10532x16036 : directEndpoint [3,3,3,3,2] [3,3,2,2,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x256584 : directEndpoint [3,3,3,3,2,2,1,1] [4,3,3,2,2,1,1,1,1] = (-1 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],5),([3,3,3,1,1,1,1,1],10),([3,3,3,3,2],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16036,node16164x16036,node10532x16036,by simp⟩

theorem node16272x16036 : directEndpoint [5,3,1,1,1,1,1,1] [3,3,2,2,1,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x16036 : directEndpoint [5,3,2,2,2] [3,3,2,2,1,1,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x256584 : directEndpoint [5,3,2,2,2,2,1,1] [4,3,3,2,2,1,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],5),([5,3,1,1,1,1,1,1],4),([5,3,2,2,2],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16036,node16272x16036,node10896x16036,by simp⟩

theorem node12560x16036 : directEndpoint [5,4,4,1] [3,3,2,2,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x256584 : directEndpoint [5,4,4,1,1,1,1,1] [4,3,3,2,2,1,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],10),([5,3,1,1,1,1,1,1],4),([5,4,4,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16036,node16272x16036,node12560x16036,by simp⟩

theorem node168208x256584 : directEndpoint [5,4,4,3,2] [4,3,3,2,2,1,1,1,1] = (3 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],-6),([5,3,2,2,2],3),([5,4,4,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16036,node10896x16036,node12560x16036,by simp⟩

theorem node3838224x4105352 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,3,3,2,2,1,1,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-1),([5,3,2,2,2,2,1,1],-6),([5,4,4,1,1,1,1,1],12),([5,4,4,3,2],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x256584,node240272x256584,node258320x256584,node168208x256584,by simp⟩

theorem node12872x16036 : directEndpoint [4,3,3,3,1] [3,3,2,2,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14864x16036 : directEndpoint [5,5,2,1,1] [3,3,2,2,1,1,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8720x16036 : directEndpoint [5,5,4] [3,3,2,2,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205328x256584 : directEndpoint [5,5,4,3,1] [4,3,3,2,2,1,1,1,1] = (-3 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],-6),([5,5,2,1,1],3),([5,5,4],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x16036,node14864x16036,node8720x16036,by simp⟩

theorem node205952x256584 : directEndpoint [8,3,3,3,1] [4,3,3,2,2,1,1,1,1] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x256584 : directEndpoint [8,6,2,1,1] [4,3,3,2,2,1,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x256584 : directEndpoint [8,6,4] [4,3,3,2,2,1,1,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4105352 : directEndpoint [8,6,4,3,1] [4,4,3,3,2,2,1,1,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-3),([8,3,3,3,1],-12),([8,6,2,1,1],6),([8,6,4],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x256584,node205952x256584,node237696x256584,node139392x256584,by simp⟩

theorem node122822784x131371280 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,3,3,2,2,1,1,1,1] = (-16 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],8),([8,6,4,3,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4105352,node3285120x4105352,by simp⟩

theorem pass131371280 : sourceCheck [5,4,4,3,3,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131371280]
  decide +kernel

theorem node15018x10916 : directEndpoint [2,2,2,2,2,2,1,1] [3,3,2,2,2,2] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2026x1364 : directEndpoint [2,2,2,1,1,1,1,1] [3,2,2,2,2] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2036x1364 : directEndpoint [3,2,1,1,1,1,1,1] [3,2,2,2,2] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1828x1364 : directEndpoint [3,3,3,1,1] [3,2,2,2,2] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x10916 : directEndpoint [3,3,3,1,1,1,1,1] [3,3,2,2,2,2] = (-6 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],-3),([3,2,1,1,1,1,1,1],-1),([3,3,3,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x1364,node2036x1364,node1828x1364,by simp⟩

theorem node10532x10916 : directEndpoint [3,3,3,3,2] [3,3,2,2,2,2] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x174664 : directEndpoint [3,3,3,3,2,2,1,1] [4,3,3,2,2,2,2] = (3 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-3),([3,3,3,1,1,1,1,1],-6),([3,3,3,3,2],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x10916,node16164x10916,node10532x10916,by simp⟩

theorem node16272x10916 : directEndpoint [5,3,1,1,1,1,1,1] [3,3,2,2,2,2] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x10916 : directEndpoint [5,3,2,2,2] [3,3,2,2,2,2] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x174664 : directEndpoint [5,3,2,2,2,2,1,1] [4,3,3,2,2,2,2] = (2 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-3),([5,3,1,1,1,1,1,1],-4),([5,3,2,2,2],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x10916,node16272x10916,node10896x10916,by simp⟩

theorem node12560x10916 : directEndpoint [5,4,4,1] [3,3,2,2,2,2] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x174664 : directEndpoint [5,4,4,1,1,1,1,1] [4,3,3,2,2,2,2] = (4 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],-6),([5,3,1,1,1,1,1,1],-4),([5,4,4,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x10916,node16272x10916,node12560x10916,by simp⟩

theorem node168208x174664 : directEndpoint [5,4,4,3,2] [4,3,3,2,2,2,2] = (7 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],6),([5,3,2,2,2],-5),([5,4,4,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x10916,node10896x10916,node12560x10916,by simp⟩

theorem node3838224x2794632 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,3,3,2,2,2,2] = (16 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],3),([5,3,2,2,2,2,1,1],2),([5,4,4,1,1,1,1,1],4),([5,4,4,3,2],7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x174664,node240272x174664,node258320x174664,node168208x174664,by simp⟩

theorem node12872x10916 : directEndpoint [4,3,3,3,1] [3,3,2,2,2,2] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14864x10916 : directEndpoint [5,5,2,1,1] [3,3,2,2,2,2] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8720x10916 : directEndpoint [5,5,4] [3,3,2,2,2,2] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205328x174664 : directEndpoint [5,5,4,3,1] [4,3,3,2,2,2,2] = (-7 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],-6),([5,5,2,1,1],-5),([5,5,4],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x10916,node14864x10916,node8720x10916,by simp⟩

theorem node205952x174664 : directEndpoint [8,3,3,3,1] [4,3,3,2,2,2,2] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x174664 : directEndpoint [8,6,2,1,1] [4,3,3,2,2,2,2] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x174664 : directEndpoint [8,6,4] [4,3,3,2,2,2,2] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x2794632 : directEndpoint [8,6,4,3,1] [4,4,3,3,2,2,2,2] = (16 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-7),([8,3,3,3,1],-4),([8,6,2,1,1],-2),([8,6,4],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x174664,node205952x174664,node237696x174664,node139392x174664,by simp⟩

theorem node122822784x89428240 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,3,3,2,2,2,2] = (-32 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],16),([8,6,4,3,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x2794632,node3285120x2794632,by simp⟩

theorem pass89428240 : sourceCheck [5,4,4,3,3,2,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89428240]
  decide +kernel

theorem node15018x16164 : directEndpoint [2,2,2,2,2,2,1,1] [3,3,3,1,1,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2026x2020 : directEndpoint [2,2,2,1,1,1,1,1] [3,3,1,1,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2036x2020 : directEndpoint [3,2,1,1,1,1,1,1] [3,3,1,1,1,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1828x2020 : directEndpoint [3,3,3,1,1] [3,3,1,1,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x16164 : directEndpoint [3,3,3,1,1,1,1,1] [3,3,3,1,1,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],2),([3,2,1,1,1,1,1,1],3),([3,3,3,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x2020,node2036x2020,node1828x2020,by simp⟩

theorem node10532x16164 : directEndpoint [3,3,3,3,2] [3,3,3,1,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x258632 : directEndpoint [3,3,3,3,2,2,1,1] [4,3,3,3,1,1,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],2),([3,3,3,1,1,1,1,1],-4),([3,3,3,3,2],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16164,node16164x16164,node10532x16164,by simp⟩

theorem node16272x16164 : directEndpoint [5,3,1,1,1,1,1,1] [3,3,3,1,1,1,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x16164 : directEndpoint [5,3,2,2,2] [3,3,3,1,1,1,1,1] = (7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x258632 : directEndpoint [5,3,2,2,2,2,1,1] [4,3,3,3,1,1,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],2),([5,3,1,1,1,1,1,1],1),([5,3,2,2,2],7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16164,node16272x16164,node10896x16164,by simp⟩

theorem node12560x16164 : directEndpoint [5,4,4,1] [3,3,3,1,1,1,1,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x258632 : directEndpoint [5,4,4,1,1,1,1,1] [4,3,3,3,1,1,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],-4),([5,3,1,1,1,1,1,1],1),([5,4,4,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16164,node16272x16164,node12560x16164,by simp⟩

theorem node168208x258632 : directEndpoint [5,4,4,3,2] [4,3,3,3,1,1,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],12),([5,3,2,2,2],7),([5,4,4,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16164,node10896x16164,node12560x16164,by simp⟩

theorem node3838224x4138120 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,3,3,3,1,1,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],6),([5,3,2,2,2,2,1,1],4),([5,4,4,1,1,1,1,1],-20),([5,4,4,3,2],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x258632,node240272x258632,node258320x258632,node168208x258632,by simp⟩

theorem node12872x16164 : directEndpoint [4,3,3,3,1] [3,3,3,1,1,1,1,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14864x16164 : directEndpoint [5,5,2,1,1] [3,3,3,1,1,1,1,1] = (7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8720x16164 : directEndpoint [5,5,4] [3,3,3,1,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205328x258632 : directEndpoint [5,5,4,3,1] [4,3,3,3,1,1,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],15),([5,5,2,1,1],7),([5,5,4],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x16164,node14864x16164,node8720x16164,by simp⟩

theorem node205952x258632 : directEndpoint [8,3,3,3,1] [4,3,3,3,1,1,1,1,1] = (20 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x258632 : directEndpoint [8,6,2,1,1] [4,3,3,3,1,1,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x258632 : directEndpoint [8,6,4] [4,3,3,3,1,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4138120 : directEndpoint [8,6,4,3,1] [4,4,3,3,3,1,1,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-4),([8,3,3,3,1],20),([8,6,2,1,1],-4),([8,6,4],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x258632,node205952x258632,node237696x258632,node139392x258632,by simp⟩

theorem node122822784x132419856 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,3,3,3,1,1,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-6),([8,6,4,3,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4138120,node3285120x4138120,by simp⟩

theorem pass132419856 : sourceCheck [5,4,4,3,3,3,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132419856]
  decide +kernel

theorem node15018x13604 : directEndpoint [2,2,2,2,2,2,1,1] [3,3,3,2,2,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2026x1700 : directEndpoint [2,2,2,1,1,1,1,1] [3,3,2,2,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2036x1700 : directEndpoint [3,2,1,1,1,1,1,1] [3,3,2,2,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1828x1700 : directEndpoint [3,3,3,1,1] [3,3,2,2,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x13604 : directEndpoint [3,3,3,1,1,1,1,1] [3,3,3,2,2,1] = (4 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],2),([3,2,1,1,1,1,1,1],-1),([3,3,3,1,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x1700,node2036x1700,node1828x1700,by simp⟩

theorem node10532x13604 : directEndpoint [3,3,3,3,2] [3,3,3,2,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x217672 : directEndpoint [3,3,3,3,2,2,1,1] [4,3,3,3,2,2,1] = (2 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],2),([3,3,3,1,1,1,1,1],4),([3,3,3,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x13604,node16164x13604,node10532x13604,by simp⟩

theorem node16272x13604 : directEndpoint [5,3,1,1,1,1,1,1] [3,3,3,2,2,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x13604 : directEndpoint [5,3,2,2,2] [3,3,3,2,2,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x217672 : directEndpoint [5,3,2,2,2,2,1,1] [4,3,3,3,2,2,1] = (0 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],2),([5,3,1,1,1,1,1,1],1),([5,3,2,2,2],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x13604,node16272x13604,node10896x13604,by simp⟩

theorem node12560x13604 : directEndpoint [5,4,4,1] [3,3,3,2,2,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x217672 : directEndpoint [5,4,4,1,1,1,1,1] [4,3,3,3,2,2,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],4),([5,3,1,1,1,1,1,1],1),([5,4,4,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x13604,node16272x13604,node12560x13604,by simp⟩

theorem node168208x217672 : directEndpoint [5,4,4,3,2] [4,3,3,3,2,2,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],0),([5,3,2,2,2],3),([5,4,4,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x13604,node10896x13604,node12560x13604,by simp⟩

theorem node3838224x3482760 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,3,3,3,2,2,1] = (2 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],2),([5,3,2,2,2,2,1,1],0),([5,4,4,1,1,1,1,1],0),([5,4,4,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x217672,node240272x217672,node258320x217672,node168208x217672,by simp⟩

theorem node12872x13604 : directEndpoint [4,3,3,3,1] [3,3,3,2,2,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14864x13604 : directEndpoint [5,5,2,1,1] [3,3,3,2,2,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8720x13604 : directEndpoint [5,5,4] [3,3,3,2,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205328x217672 : directEndpoint [5,5,4,3,1] [4,3,3,3,2,2,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],3),([5,5,2,1,1],3),([5,5,4],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x13604,node14864x13604,node8720x13604,by simp⟩

theorem node205952x217672 : directEndpoint [8,3,3,3,1] [4,3,3,3,2,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x217672 : directEndpoint [8,6,2,1,1] [4,3,3,3,2,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x217672 : directEndpoint [8,6,4] [4,3,3,3,2,2,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x3482760 : directEndpoint [8,6,4,3,1] [4,4,3,3,3,2,2,1] = (2 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],0),([8,3,3,3,1],0),([8,6,2,1,1],0),([8,6,4],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x217672,node205952x217672,node237696x217672,node139392x217672,by simp⟩

theorem node122822784x111448336 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,3,3,3,2,2,1] = (-4 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],2),([8,6,4,3,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3482760,node3285120x3482760,by simp⟩

theorem pass111448336 : sourceCheck [5,4,4,3,3,3,2,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x111448336]
  decide +kernel

theorem node15018x14628 : directEndpoint [2,2,2,2,2,2,1,1] [3,3,3,3,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2026x1828 : directEndpoint [2,2,2,1,1,1,1,1] [3,3,3,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2036x1828 : directEndpoint [3,2,1,1,1,1,1,1] [3,3,3,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node1828x1828 : directEndpoint [3,3,3,1,1] [3,3,3,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x14628 : directEndpoint [3,3,3,1,1,1,1,1] [3,3,3,3,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([2,2,2,1,1,1,1,1],2),([3,2,1,1,1,1,1,1],-3),([3,3,3,1,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2026x1828,node2036x1828,node1828x1828,by simp⟩

theorem node10532x14628 : directEndpoint [3,3,3,3,2] [3,3,3,3,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x234056 : directEndpoint [3,3,3,3,2,2,1,1] [4,3,3,3,3,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],2),([3,3,3,1,1,1,1,1],8),([3,3,3,3,2],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x14628,node16164x14628,node10532x14628,by simp⟩

theorem node16272x14628 : directEndpoint [5,3,1,1,1,1,1,1] [3,3,3,3,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x14628 : directEndpoint [5,3,2,2,2] [3,3,3,3,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x234056 : directEndpoint [5,3,2,2,2,2,1,1] [4,3,3,3,3,1,1] = (1 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],2),([5,3,1,1,1,1,1,1],1),([5,3,2,2,2],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x14628,node16272x14628,node10896x14628,by simp⟩

theorem node12560x14628 : directEndpoint [5,4,4,1] [3,3,3,3,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x234056 : directEndpoint [5,4,4,1,1,1,1,1] [4,3,3,3,3,1,1] = (1 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],8),([5,3,1,1,1,1,1,1],1),([5,4,4,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x14628,node16272x14628,node12560x14628,by simp⟩

theorem node168208x234056 : directEndpoint [5,4,4,3,2] [4,3,3,3,3,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],-6),([5,3,2,2,2],4),([5,4,4,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x14628,node10896x14628,node12560x14628,by simp⟩

theorem node3838224x3744904 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,3,3,3,3,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],0),([5,3,2,2,2,2,1,1],1),([5,4,4,1,1,1,1,1],1),([5,4,4,3,2],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x234056,node240272x234056,node258320x234056,node168208x234056,by simp⟩

theorem node12872x14628 : directEndpoint [4,3,3,3,1] [3,3,3,3,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14864x14628 : directEndpoint [5,5,2,1,1] [3,3,3,3,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node8720x14628 : directEndpoint [5,5,4] [3,3,3,3,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205328x234056 : directEndpoint [5,5,4,3,1] [4,3,3,3,3,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,1],6),([5,5,2,1,1],4),([5,5,4],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12872x14628,node14864x14628,node8720x14628,by simp⟩

theorem node205952x234056 : directEndpoint [8,3,3,3,1] [4,3,3,3,3,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x234056 : directEndpoint [8,6,2,1,1] [4,3,3,3,3,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x234056 : directEndpoint [8,6,4] [4,3,3,3,3,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x3744904 : directEndpoint [8,6,4,3,1] [4,4,3,3,3,3,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],8),([8,3,3,3,1],-1),([8,6,2,1,1],-1),([8,6,4],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x234056,node205952x234056,node237696x234056,node139392x234056,by simp⟩

theorem node122822784x119836944 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,3,3,3,3,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-6),([8,6,4,3,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3744904,node3285120x3744904,by simp⟩

theorem pass119836944 : sourceCheck [5,4,4,3,3,3,3,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x119836944]
  decide +kernel

theorem node15018x16360 : directEndpoint [2,2,2,2,2,2,1,1] [4,2,1,1,1,1,1,1,1,1] = (7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x16360 : directEndpoint [3,3,3,1,1,1,1,1] [4,2,1,1,1,1,1,1,1,1] = (-7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10532x16360 : directEndpoint [3,3,3,3,2] [4,2,1,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x261768 : directEndpoint [3,3,3,3,2,2,1,1] [4,4,2,1,1,1,1,1,1,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],7),([3,3,3,1,1,1,1,1],-7),([3,3,3,3,2],-42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16360,node16164x16360,node10532x16360,by simp⟩

theorem node16272x16360 : directEndpoint [5,3,1,1,1,1,1,1] [4,2,1,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x16360 : directEndpoint [5,3,2,2,2] [4,2,1,1,1,1,1,1,1,1] = (77 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x261768 : directEndpoint [5,3,2,2,2,2,1,1] [4,4,2,1,1,1,1,1,1,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],7),([5,3,1,1,1,1,1,1],-42),([5,3,2,2,2],77)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16360,node16272x16360,node10896x16360,by simp⟩

theorem node12560x16360 : directEndpoint [5,4,4,1] [4,2,1,1,1,1,1,1,1,1] = (-77 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x261768 : directEndpoint [5,4,4,1,1,1,1,1] [4,4,2,1,1,1,1,1,1,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],-7),([5,3,1,1,1,1,1,1],-42),([5,4,4,1],-77)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16360,node16272x16360,node12560x16360,by simp⟩

theorem node168208x261768 : directEndpoint [5,4,4,3,2] [4,4,2,1,1,1,1,1,1,1,1] = (112 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x4188296 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,4,2,1,1,1,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-56),([5,3,2,2,2,2,1,1],112),([5,4,4,1,1,1,1,1],112),([5,4,4,3,2],112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x261768,node240272x261768,node258320x261768,node168208x261768,by simp⟩

theorem node205328x261768 : directEndpoint [5,5,4,3,1] [4,4,2,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x261768 : directEndpoint [8,3,3,3,1] [4,4,2,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x261768 : directEndpoint [8,6,2,1,1] [4,4,2,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x261768 : directEndpoint [8,6,4] [4,4,2,1,1,1,1,1,1,1,1] = (56 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4188296 : directEndpoint [8,6,4,3,1] [4,4,4,2,1,1,1,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-112),([8,3,3,3,1],-112),([8,6,2,1,1],-112),([8,6,4],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x261768,node205952x261768,node237696x261768,node139392x261768,by simp⟩

theorem node122822784x134025488 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,4,2,1,1,1,1,1,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],280),([8,6,4,3,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4188296,node3285120x4188296,by simp⟩

theorem pass134025488 : sourceCheck [5,4,4,4,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134025488]
  decide +kernel

theorem node15018x16040 : directEndpoint [2,2,2,2,2,2,1,1] [4,2,2,2,1,1,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x16040 : directEndpoint [3,3,3,1,1,1,1,1] [4,2,2,2,1,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10532x16040 : directEndpoint [3,3,3,3,2] [4,2,2,2,1,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x256648 : directEndpoint [3,3,3,3,2,2,1,1] [4,4,2,2,2,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],3),([3,3,3,1,1,1,1,1],-3),([3,3,3,3,2],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16040,node16164x16040,node10532x16040,by simp⟩

theorem node16272x16040 : directEndpoint [5,3,1,1,1,1,1,1] [4,2,2,2,1,1,1,1] = (14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x16040 : directEndpoint [5,3,2,2,2] [4,2,2,2,1,1,1,1] = (-7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x256648 : directEndpoint [5,3,2,2,2,2,1,1] [4,4,2,2,2,1,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],3),([5,3,1,1,1,1,1,1],14),([5,3,2,2,2],-7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16040,node16272x16040,node10896x16040,by simp⟩

theorem node12560x16040 : directEndpoint [5,4,4,1] [4,2,2,2,1,1,1,1] = (7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x256648 : directEndpoint [5,4,4,1,1,1,1,1] [4,4,2,2,2,1,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],-3),([5,3,1,1,1,1,1,1],14),([5,4,4,1],7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16040,node16272x16040,node12560x16040,by simp⟩

theorem node168208x256648 : directEndpoint [5,4,4,3,2] [4,4,2,2,2,1,1,1,1] = (-16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x4106376 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,4,2,2,2,1,1,1,1] = (-72 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-8),([5,3,2,2,2,2,1,1],-24),([5,4,4,1,1,1,1,1],-24),([5,4,4,3,2],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x256648,node240272x256648,node258320x256648,node168208x256648,by simp⟩

theorem node205328x256648 : directEndpoint [5,5,4,3,1] [4,4,2,2,2,1,1,1,1] = (16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x256648 : directEndpoint [8,3,3,3,1] [4,4,2,2,2,1,1,1,1] = (24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x256648 : directEndpoint [8,6,2,1,1] [4,4,2,2,2,1,1,1,1] = (24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x256648 : directEndpoint [8,6,4] [4,4,2,2,2,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4106376 : directEndpoint [8,6,4,3,1] [4,4,4,2,2,2,1,1,1,1] = (-72 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],16),([8,3,3,3,1],24),([8,6,2,1,1],24),([8,6,4],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x256648,node205952x256648,node237696x256648,node139392x256648,by simp⟩

theorem node122822784x131404048 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,4,2,2,2,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-72),([8,6,4,3,1],-72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4106376,node3285120x4106376,by simp⟩

theorem pass131404048 : sourceCheck [5,4,4,4,2,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131404048]
  decide +kernel

theorem node15018x10920 : directEndpoint [2,2,2,2,2,2,1,1] [4,2,2,2,2,2] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x10920 : directEndpoint [3,3,3,1,1,1,1,1] [4,2,2,2,2,2] = (-15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10532x10920 : directEndpoint [3,3,3,3,2] [4,2,2,2,2,2] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x174728 : directEndpoint [3,3,3,3,2,2,1,1] [4,4,2,2,2,2,2] = (-40 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],15),([3,3,3,1,1,1,1,1],-15),([3,3,3,3,2],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x10920,node16164x10920,node10532x10920,by simp⟩

theorem node16272x10920 : directEndpoint [5,3,1,1,1,1,1,1] [4,2,2,2,2,2] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x10920 : directEndpoint [5,3,2,2,2] [4,2,2,2,2,2] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x174728 : directEndpoint [5,3,2,2,2,2,1,1] [4,4,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],15),([5,3,1,1,1,1,1,1],-10),([5,3,2,2,2],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x10920,node16272x10920,node10896x10920,by simp⟩

theorem node12560x10920 : directEndpoint [5,4,4,1] [4,2,2,2,2,2] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x174728 : directEndpoint [5,4,4,1,1,1,1,1] [4,4,2,2,2,2,2] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],-15),([5,3,1,1,1,1,1,1],-10),([5,4,4,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x10920,node16272x10920,node12560x10920,by simp⟩

theorem node168208x174728 : directEndpoint [5,4,4,3,2] [4,4,2,2,2,2,2] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x2795656 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,4,2,2,2,2,2] = (-40 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-40),([5,3,2,2,2,2,1,1],0),([5,4,4,1,1,1,1,1],0),([5,4,4,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x174728,node240272x174728,node258320x174728,node168208x174728,by simp⟩

theorem node205328x174728 : directEndpoint [5,5,4,3,1] [4,4,2,2,2,2,2] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x174728 : directEndpoint [8,3,3,3,1] [4,4,2,2,2,2,2] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x174728 : directEndpoint [8,6,2,1,1] [4,4,2,2,2,2,2] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x174728 : directEndpoint [8,6,4] [4,4,2,2,2,2,2] = (40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x2795656 : directEndpoint [8,6,4,3,1] [4,4,4,2,2,2,2,2] = (-40 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],0),([8,3,3,3,1],0),([8,6,2,1,1],0),([8,6,4],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x174728,node205952x174728,node237696x174728,node139392x174728,by simp⟩

theorem node122822784x89461008 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,4,2,2,2,2,2] = (80 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-40),([8,6,4,3,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x2795656,node3285120x2795656,by simp⟩

theorem pass89461008 : sourceCheck [5,4,4,4,2,2,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89461008]
  decide +kernel

theorem node15018x16200 : directEndpoint [2,2,2,2,2,2,1,1] [4,3,2,1,1,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x16200 : directEndpoint [3,3,3,1,1,1,1,1] [4,3,2,1,1,1,1,1] = (-7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10532x16200 : directEndpoint [3,3,3,3,2] [4,3,2,1,1,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x259208 : directEndpoint [3,3,3,3,2,2,1,1] [4,4,3,2,1,1,1,1,1] = (-5 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],4),([3,3,3,1,1,1,1,1],-7),([3,3,3,3,2],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16200,node16164x16200,node10532x16200,by simp⟩

theorem node16272x16200 : directEndpoint [5,3,1,1,1,1,1,1] [4,3,2,1,1,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x16200 : directEndpoint [5,3,2,2,2] [4,3,2,1,1,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x259208 : directEndpoint [5,3,2,2,2,2,1,1] [4,4,3,2,1,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],4),([5,3,1,1,1,1,1,1],6),([5,3,2,2,2],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16200,node16272x16200,node10896x16200,by simp⟩

theorem node12560x16200 : directEndpoint [5,4,4,1] [4,3,2,1,1,1,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x259208 : directEndpoint [5,4,4,1,1,1,1,1] [4,4,3,2,1,1,1,1,1] = (-14 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],-7),([5,3,1,1,1,1,1,1],6),([5,4,4,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16200,node16272x16200,node12560x16200,by simp⟩

theorem node168208x259208 : directEndpoint [5,4,4,3,2] [4,4,3,2,1,1,1,1,1] = (7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x4147336 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,4,3,2,1,1,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-5),([5,3,2,2,2,2,1,1],-8),([5,4,4,1,1,1,1,1],-14),([5,4,4,3,2],7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x259208,node240272x259208,node258320x259208,node168208x259208,by simp⟩

theorem node205328x259208 : directEndpoint [5,5,4,3,1] [4,4,3,2,1,1,1,1,1] = (-7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x259208 : directEndpoint [8,3,3,3,1] [4,4,3,2,1,1,1,1,1] = (14 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x259208 : directEndpoint [8,6,2,1,1] [4,4,3,2,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x259208 : directEndpoint [8,6,4] [4,4,3,2,1,1,1,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4147336 : directEndpoint [8,6,4,3,1] [4,4,4,3,2,1,1,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-7),([8,3,3,3,1],14),([8,6,2,1,1],8),([8,6,4],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x259208,node205952x259208,node237696x259208,node139392x259208,by simp⟩

theorem node122822784x132714768 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,4,3,2,1,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-20),([8,6,4,3,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4147336,node3285120x4147336,by simp⟩

theorem pass132714768 : sourceCheck [5,4,4,4,3,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132714768]
  decide +kernel

theorem node15018x13640 : directEndpoint [2,2,2,2,2,2,1,1] [4,3,2,2,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x13640 : directEndpoint [3,3,3,1,1,1,1,1] [4,3,2,2,2,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10532x13640 : directEndpoint [3,3,3,3,2] [4,3,2,2,2,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x218248 : directEndpoint [3,3,3,3,2,2,1,1] [4,4,3,2,2,2,1] = (-5 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],0),([3,3,3,1,1,1,1,1],-3),([3,3,3,3,2],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x13640,node16164x13640,node10532x13640,by simp⟩

theorem node16272x13640 : directEndpoint [5,3,1,1,1,1,1,1] [4,3,2,2,2,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x13640 : directEndpoint [5,3,2,2,2] [4,3,2,2,2,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x218248 : directEndpoint [5,3,2,2,2,2,1,1] [4,4,3,2,2,2,1] = (0 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],0),([5,3,1,1,1,1,1,1],2),([5,3,2,2,2],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x13640,node16272x13640,node10896x13640,by simp⟩

theorem node12560x13640 : directEndpoint [5,4,4,1] [4,3,2,2,2,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x218248 : directEndpoint [5,4,4,1,1,1,1,1] [4,4,3,2,2,2,1] = (-6 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],-3),([5,3,1,1,1,1,1,1],2),([5,4,4,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x13640,node16272x13640,node12560x13640,by simp⟩

theorem node168208x218248 : directEndpoint [5,4,4,3,2] [4,4,3,2,2,2,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x3491976 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,4,3,2,2,2,1] = (-12 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-5),([5,3,2,2,2,2,1,1],0),([5,4,4,1,1,1,1,1],-6),([5,4,4,3,2],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x218248,node240272x218248,node258320x218248,node168208x218248,by simp⟩

theorem node205328x218248 : directEndpoint [5,5,4,3,1] [4,4,3,2,2,2,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x218248 : directEndpoint [8,3,3,3,1] [4,4,3,2,2,2,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x218248 : directEndpoint [8,6,2,1,1] [4,4,3,2,2,2,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x218248 : directEndpoint [8,6,4] [4,4,3,2,2,2,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x3491976 : directEndpoint [8,6,4,3,1] [4,4,4,3,2,2,2,1] = (-12 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],1),([8,3,3,3,1],6),([8,6,2,1,1],0),([8,6,4],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x218248,node205952x218248,node237696x218248,node139392x218248,by simp⟩

theorem node122822784x111743248 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,4,3,2,2,2,1] = (24 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-12),([8,6,4,3,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3491976,node3285120x3491976,by simp⟩

theorem pass111743248 : sourceCheck [5,4,4,4,3,2,2,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x111743248]
  decide +kernel

theorem node15018x14920 : directEndpoint [2,2,2,2,2,2,1,1] [4,3,3,2,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x14920 : directEndpoint [3,3,3,1,1,1,1,1] [4,3,3,2,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10532x14920 : directEndpoint [3,3,3,3,2] [4,3,3,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x238728 : directEndpoint [3,3,3,3,2,2,1,1] [4,4,3,3,2,1,1] = (1 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],1),([3,3,3,1,1,1,1,1],2),([3,3,3,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x14920,node16164x14920,node10532x14920,by simp⟩

theorem node16272x14920 : directEndpoint [5,3,1,1,1,1,1,1] [4,3,3,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x14920 : directEndpoint [5,3,2,2,2] [4,3,3,2,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x238728 : directEndpoint [5,3,2,2,2,2,1,1] [4,4,3,3,2,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],1),([5,3,1,1,1,1,1,1],0),([5,3,2,2,2],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x14920,node16272x14920,node10896x14920,by simp⟩

theorem node12560x14920 : directEndpoint [5,4,4,1] [4,3,3,2,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x238728 : directEndpoint [5,4,4,1,1,1,1,1] [4,4,3,3,2,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],2),([5,3,1,1,1,1,1,1],0),([5,4,4,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x14920,node16272x14920,node12560x14920,by simp⟩

theorem node168208x238728 : directEndpoint [5,4,4,3,2] [4,4,3,3,2,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x3819656 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,4,3,3,2,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],1),([5,3,2,2,2,2,1,1],-2),([5,4,4,1,1,1,1,1],4),([5,4,4,3,2],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x238728,node240272x238728,node258320x238728,node168208x238728,by simp⟩

theorem node205328x238728 : directEndpoint [5,5,4,3,1] [4,4,3,3,2,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x238728 : directEndpoint [8,3,3,3,1] [4,4,3,3,2,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x238728 : directEndpoint [8,6,2,1,1] [4,4,3,3,2,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x238728 : directEndpoint [8,6,4] [4,4,3,3,2,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x3819656 : directEndpoint [8,6,4,3,1] [4,4,4,3,3,2,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-1),([8,3,3,3,1],-4),([8,6,2,1,1],2),([8,6,4],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x238728,node205952x238728,node237696x238728,node139392x238728,by simp⟩

theorem node122822784x122229008 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,4,3,3,2,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],4),([8,6,4,3,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3819656,node3285120x3819656,by simp⟩

theorem pass122229008 : sourceCheck [5,4,4,4,3,3,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x122229008]
  decide +kernel

theorem node15018x16264 : directEndpoint [2,2,2,2,2,2,1,1] [4,4,1,1,1,1,1,1] = (13 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x16264 : directEndpoint [3,3,3,1,1,1,1,1] [4,4,1,1,1,1,1,1] = (-13 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10532x16264 : directEndpoint [3,3,3,3,2] [4,4,1,1,1,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x260232 : directEndpoint [3,3,3,3,2,2,1,1] [4,4,4,1,1,1,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],13),([3,3,3,1,1,1,1,1],-13),([3,3,3,3,2],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16264,node16164x16264,node10532x16264,by simp⟩

theorem node16272x16264 : directEndpoint [5,3,1,1,1,1,1,1] [4,4,1,1,1,1,1,1] = (18 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x16264 : directEndpoint [5,3,2,2,2] [4,4,1,1,1,1,1,1] = (-13 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x260232 : directEndpoint [5,3,2,2,2,2,1,1] [4,4,4,1,1,1,1,1,1] = (-44 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],13),([5,3,1,1,1,1,1,1],18),([5,3,2,2,2],-13)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16264,node16272x16264,node10896x16264,by simp⟩

theorem node12560x16264 : directEndpoint [5,4,4,1] [4,4,1,1,1,1,1,1] = (13 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x260232 : directEndpoint [5,4,4,1,1,1,1,1] [4,4,4,1,1,1,1,1,1] = (-44 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],-13),([5,3,1,1,1,1,1,1],18),([5,4,4,1],13)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x16264,node16272x16264,node12560x16264,by simp⟩

theorem node168208x260232 : directEndpoint [5,4,4,3,2] [4,4,4,1,1,1,1,1,1] = (-24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x4163720 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,4,4,1,1,1,1,1,1] = (-136 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-24),([5,3,2,2,2,2,1,1],-44),([5,4,4,1,1,1,1,1],-44),([5,4,4,3,2],-24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x260232,node240272x260232,node258320x260232,node168208x260232,by simp⟩

theorem node205328x260232 : directEndpoint [5,5,4,3,1] [4,4,4,1,1,1,1,1,1] = (24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x260232 : directEndpoint [8,3,3,3,1] [4,4,4,1,1,1,1,1,1] = (44 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x260232 : directEndpoint [8,6,2,1,1] [4,4,4,1,1,1,1,1,1] = (44 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x260232 : directEndpoint [8,6,4] [4,4,4,1,1,1,1,1,1] = (24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4163720 : directEndpoint [8,6,4,3,1] [4,4,4,4,1,1,1,1,1,1] = (-136 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],24),([8,3,3,3,1],44),([8,6,2,1,1],44),([8,6,4],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x260232,node205952x260232,node237696x260232,node139392x260232,by simp⟩

theorem node122822784x133239056 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,4,4,1,1,1,1,1,1] = (272 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-136),([8,6,4,3,1],-136)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4163720,node3285120x4163720,by simp⟩

theorem pass133239056 : sourceCheck [5,4,4,4,4,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133239056]
  decide +kernel

theorem node15018x14984 : directEndpoint [2,2,2,2,2,2,1,1] [4,4,2,2,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x14984 : directEndpoint [3,3,3,1,1,1,1,1] [4,4,2,2,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10532x14984 : directEndpoint [3,3,3,3,2] [4,4,2,2,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x239752 : directEndpoint [3,3,3,3,2,2,1,1] [4,4,4,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],1),([3,3,3,1,1,1,1,1],-1),([3,3,3,3,2],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x14984,node16164x14984,node10532x14984,by simp⟩

theorem node16272x14984 : directEndpoint [5,3,1,1,1,1,1,1] [4,4,2,2,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x14984 : directEndpoint [5,3,2,2,2] [4,4,2,2,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x239752 : directEndpoint [5,3,2,2,2,2,1,1] [4,4,4,2,2,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],1),([5,3,1,1,1,1,1,1],2),([5,3,2,2,2],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x14984,node16272x14984,node10896x14984,by simp⟩

theorem node12560x14984 : directEndpoint [5,4,4,1] [4,4,2,2,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x239752 : directEndpoint [5,4,4,1,1,1,1,1] [4,4,4,2,2,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],-1),([5,3,1,1,1,1,1,1],2),([5,4,4,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x14984,node16272x14984,node12560x14984,by simp⟩

theorem node168208x239752 : directEndpoint [5,4,4,3,2] [4,4,4,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x3836040 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,4,4,2,2,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],0),([5,3,2,2,2,2,1,1],-4),([5,4,4,1,1,1,1,1],-4),([5,4,4,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x239752,node240272x239752,node258320x239752,node168208x239752,by simp⟩

theorem node205328x239752 : directEndpoint [5,5,4,3,1] [4,4,4,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x239752 : directEndpoint [8,3,3,3,1] [4,4,4,2,2,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x239752 : directEndpoint [8,6,2,1,1] [4,4,4,2,2,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x239752 : directEndpoint [8,6,4] [4,4,4,2,2,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x3836040 : directEndpoint [8,6,4,3,1] [4,4,4,4,2,2,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],0),([8,3,3,3,1],4),([8,6,2,1,1],4),([8,6,4],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x239752,node205952x239752,node237696x239752,node139392x239752,by simp⟩

theorem node122822784x122753296 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,4,4,2,2,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-8),([8,6,4,3,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3836040,node3285120x3836040,by simp⟩

theorem pass122753296 : sourceCheck [5,4,4,4,4,2,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x122753296]
  decide +kernel

theorem node15018x15496 : directEndpoint [2,2,2,2,2,2,1,1] [4,4,3,1,1,1] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x15496 : directEndpoint [3,3,3,1,1,1,1,1] [4,4,3,1,1,1] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10532x15496 : directEndpoint [3,3,3,3,2] [4,4,3,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x247944 : directEndpoint [3,3,3,3,2,2,1,1] [4,4,4,3,1,1,1] = (3 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-2),([3,3,3,1,1,1,1,1],-1),([3,3,3,3,2],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15496,node16164x15496,node10532x15496,by simp⟩

theorem node16272x15496 : directEndpoint [5,3,1,1,1,1,1,1] [4,4,3,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x15496 : directEndpoint [5,3,2,2,2] [4,4,3,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x247944 : directEndpoint [5,3,2,2,2,2,1,1] [4,4,4,3,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-2),([5,3,1,1,1,1,1,1],0),([5,3,2,2,2],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x15496,node16272x15496,node10896x15496,by simp⟩

theorem node12560x15496 : directEndpoint [5,4,4,1] [4,4,3,1,1,1] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x247944 : directEndpoint [5,4,4,1,1,1,1,1] [4,4,4,3,1,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],-1),([5,3,1,1,1,1,1,1],0),([5,4,4,1],1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x15496,node16272x15496,node12560x15496,by simp⟩

theorem node168208x247944 : directEndpoint [5,4,4,3,2] [4,4,4,3,1,1,1] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x3967112 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,4,4,3,1,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],3),([5,3,2,2,2,2,1,1],4),([5,4,4,1,1,1,1,1],-2),([5,4,4,3,2],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x247944,node240272x247944,node258320x247944,node168208x247944,by simp⟩

theorem node205328x247944 : directEndpoint [5,5,4,3,1] [4,4,4,3,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x247944 : directEndpoint [8,3,3,3,1] [4,4,4,3,1,1,1] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x247944 : directEndpoint [8,6,2,1,1] [4,4,4,3,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x247944 : directEndpoint [8,6,4] [4,4,4,3,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x3967112 : directEndpoint [8,6,4,3,1] [4,4,4,4,3,1,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-3),([8,3,3,3,1],2),([8,6,2,1,1],-4),([8,6,4],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x247944,node205952x247944,node237696x247944,node139392x247944,by simp⟩

theorem node122822784x126947600 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,4,4,3,1,1,1] = (-16 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],8),([8,6,4,3,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3967112,node3285120x3967112,by simp⟩

theorem pass126947600 : sourceCheck [5,4,4,4,4,3,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x126947600]
  decide +kernel

theorem node15018x9352 : directEndpoint [2,2,2,2,2,2,1,1] [4,4,3,3] = (1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x9352 : directEndpoint [3,3,3,1,1,1,1,1] [4,4,3,3] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10532x9352 : directEndpoint [3,3,3,3,2] [4,4,3,3] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x149640 : directEndpoint [3,3,3,3,2,2,1,1] [4,4,4,3,3] = (3 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],1),([3,3,3,1,1,1,1,1],2),([3,3,3,3,2],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x9352,node16164x9352,node10532x9352,by simp⟩

theorem node16272x9352 : directEndpoint [5,3,1,1,1,1,1,1] [4,4,3,3] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x9352 : directEndpoint [5,3,2,2,2] [4,4,3,3] = (-1 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x149640 : directEndpoint [5,3,2,2,2,2,1,1] [4,4,4,3,3] = (-2 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],1),([5,3,1,1,1,1,1,1],0),([5,3,2,2,2],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x9352,node16272x9352,node10896x9352,by simp⟩

theorem node12560x9352 : directEndpoint [5,4,4,1] [4,4,3,3] = (-2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x149640 : directEndpoint [5,4,4,1,1,1,1,1] [4,4,4,3,3] = (4 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],2),([5,3,1,1,1,1,1,1],0),([5,4,4,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x9352,node16272x9352,node12560x9352,by simp⟩

theorem node168208x149640 : directEndpoint [5,4,4,3,2] [4,4,4,3,3] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x2394248 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,4,4,3,3] = (8 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],3),([5,3,2,2,2,2,1,1],-2),([5,4,4,1,1,1,1,1],4),([5,4,4,3,2],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x149640,node240272x149640,node258320x149640,node168208x149640,by simp⟩

theorem node205328x149640 : directEndpoint [5,5,4,3,1] [4,4,4,3,3] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x149640 : directEndpoint [8,3,3,3,1] [4,4,4,3,3] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x149640 : directEndpoint [8,6,2,1,1] [4,4,4,3,3] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x149640 : directEndpoint [8,6,4] [4,4,4,3,3] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x2394248 : directEndpoint [8,6,4,3,1] [4,4,4,4,3,3] = (8 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],-3),([8,3,3,3,1],-4),([8,6,2,1,1],2),([8,6,4],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x149640,node205952x149640,node237696x149640,node139392x149640,by simp⟩

theorem node122822784x76615952 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,4,4,3,3] = (-16 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],8),([8,6,4,3,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x2394248,node3285120x2394248,by simp⟩

theorem pass76615952 : sourceCheck [5,4,4,4,4,3,3] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x76615952]
  decide +kernel

theorem node15018x10376 : directEndpoint [2,2,2,2,2,2,1,1] [4,4,4,2] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16164x10376 : directEndpoint [3,3,3,1,1,1,1,1] [4,4,4,2] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10532x10376 : directEndpoint [3,3,3,3,2] [4,4,4,2] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239908x166024 : directEndpoint [3,3,3,3,2,2,1,1] [4,4,4,4,2] = (-12 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],3),([3,3,3,1,1,1,1,1],-3),([3,3,3,3,2],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x10376,node16164x10376,node10532x10376,by simp⟩

theorem node16272x10376 : directEndpoint [5,3,1,1,1,1,1,1] [4,4,4,2] = (2 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10896x10376 : directEndpoint [5,3,2,2,2] [4,4,4,2] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node240272x166024 : directEndpoint [5,3,2,2,2,2,1,1] [4,4,4,4,2] = (-8 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],3),([5,3,1,1,1,1,1,1],2),([5,3,2,2,2],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x10376,node16272x10376,node10896x10376,by simp⟩

theorem node12560x10376 : directEndpoint [5,4,4,1] [4,4,4,2] = (3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node258320x166024 : directEndpoint [5,4,4,1,1,1,1,1] [4,4,4,4,2] = (-8 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1,1],-3),([5,3,1,1,1,1,1,1],2),([5,4,4,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16164x10376,node16272x10376,node12560x10376,by simp⟩

theorem node168208x166024 : directEndpoint [5,4,4,3,2] [4,4,4,4,2] = (-12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x2656392 : directEndpoint [5,4,4,3,2,2,1,1] [4,4,4,4,4,2] = (-40 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1,1],-12),([5,3,2,2,2,2,1,1],-8),([5,4,4,1,1,1,1,1],-8),([5,4,4,3,2],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239908x166024,node240272x166024,node258320x166024,node168208x166024,by simp⟩

theorem node205328x166024 : directEndpoint [5,5,4,3,1] [4,4,4,4,2] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node205952x166024 : directEndpoint [8,3,3,3,1] [4,4,4,4,2] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node237696x166024 : directEndpoint [8,6,2,1,1] [4,4,4,4,2] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node139392x166024 : directEndpoint [8,6,4] [4,4,4,4,2] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x2656392 : directEndpoint [8,6,4,3,1] [4,4,4,4,4,2] = (-40 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,1],12),([8,3,3,3,1],8),([8,6,2,1,1],8),([8,6,4],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205328x166024,node205952x166024,node237696x166024,node139392x166024,by simp⟩

theorem node122822784x85004560 : directEndpoint [8,6,4,3,2,2,1,1] [5,4,4,4,4,4,2] = (80 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-40),([8,6,4,3,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x2656392,node3285120x2656392,by simp⟩

theorem pass85004560 : sourceCheck [5,4,4,4,4,4,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x85004560]
  decide +kernel

theorem node3838224x4194128 : directEndpoint [5,4,4,3,2,2,1,1] [5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-5720 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4194128 : directEndpoint [8,6,4,3,1] [5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-5720 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134212112 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (11440 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-5720),([8,6,4,3,1],-5720)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4194128,node3285120x4194128,by simp⟩

theorem pass134212112 : sourceCheck [5,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134212112]
  decide +kernel

theorem node102672x130986 : directEndpoint [5,4,4,3,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-312 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],156),([5,4,4,1,1],-156)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32746,node28944x32746,by simp⟩

theorem node3838224x4191568 : directEndpoint [5,4,4,3,2,2,1,1] [5,2,2,2,2,1,1,1,1,1,1,1,1,1] = (312 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,1],-312)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node102672x130986,by simp⟩

theorem node3285120x4191568 : directEndpoint [8,6,4,3,1] [5,2,2,2,2,1,1,1,1,1,1,1,1,1] = (312 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,1],-312)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node102672x130986,by simp⟩

theorem node122822784x134130192 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-624 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],312),([8,6,4,3,1],312)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4191568,node3285120x4191568,by simp⟩

theorem pass134130192 : sourceCheck [5,5,2,2,2,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134130192]
  decide +kernel

theorem node102672x129706 : directEndpoint [5,4,4,3,1] [2,2,2,2,2,2,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],-60),([5,4,4,1,1],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32426,node28944x32426,by simp⟩

theorem node3838224x4150608 : directEndpoint [5,4,4,3,2,2,1,1] [5,2,2,2,2,2,2,1,1,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,1],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node102672x129706,by simp⟩

theorem node3285120x4150608 : directEndpoint [8,6,4,3,1] [5,2,2,2,2,2,2,1,1,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,1],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node102672x129706,by simp⟩

theorem node122822784x132819472 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,2,2,2,2,2,2,1,1,1,1,1] = (240 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-120),([8,6,4,3,1],-120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4150608,node3285120x4150608,by simp⟩

theorem pass132819472 : sourceCheck [5,5,2,2,2,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132819472]
  decide +kernel

theorem node102672x109226 : directEndpoint [5,4,4,3,1] [2,2,2,2,2,2,2,2,1] = (-280 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],140),([5,4,4,1,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x27306,node28944x27306,by simp⟩

theorem node3838224x3495248 : directEndpoint [5,4,4,3,2,2,1,1] [5,2,2,2,2,2,2,2,2,1] = (280 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,1],-280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node102672x109226,by simp⟩

theorem node3285120x3495248 : directEndpoint [8,6,4,3,1] [5,2,2,2,2,2,2,2,2,1] = (280 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,1],-280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node102672x109226,by simp⟩

theorem node122822784x111847952 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,2,2,2,2,2,2,2,2,1] = (-560 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],280),([8,6,4,3,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3495248,node3285120x3495248,by simp⟩

theorem pass111847952 : sourceCheck [5,5,2,2,2,2,2,2,2,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x111847952]
  decide +kernel

theorem node3838224x4192912 : directEndpoint [5,4,4,3,2,2,1,1] [5,3,2,2,1,1,1,1,1,1,1,1,1,1] = (-320 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4192912 : directEndpoint [8,6,4,3,1] [5,3,2,2,1,1,1,1,1,1,1,1,1,1] = (-320 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134173200 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,3,2,2,1,1,1,1,1,1,1,1,1,1] = (640 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-320),([8,6,4,3,1],-320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4192912,node3285120x4192912,by simp⟩

theorem pass134173200 : sourceCheck [5,5,3,2,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134173200]
  decide +kernel

theorem node3838224x4172432 : directEndpoint [5,4,4,3,2,2,1,1] [5,3,2,2,2,2,1,1,1,1,1,1] = (96 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4172432 : directEndpoint [8,6,4,3,1] [5,3,2,2,2,2,1,1,1,1,1,1] = (96 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x133517840 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,3,2,2,2,2,1,1,1,1,1,1] = (-192 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],96),([8,6,4,3,1],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4172432,node3285120x4172432,by simp⟩

theorem pass133517840 : sourceCheck [5,5,3,2,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133517840]
  decide +kernel

theorem node3838224x4193552 : directEndpoint [5,4,4,3,2,2,1,1] [5,4,2,1,1,1,1,1,1,1,1,1,1,1] = (1760 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4193552 : directEndpoint [8,6,4,3,1] [5,4,2,1,1,1,1,1,1,1,1,1,1,1] = (1760 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134193680 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,4,2,1,1,1,1,1,1,1,1,1,1,1] = (-3520 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],1760),([8,6,4,3,1],1760)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4193552,node3285120x4193552,by simp⟩

theorem pass134193680 : sourceCheck [5,5,4,2,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134193680]
  decide +kernel

theorem node6436x8170 : directEndpoint [3,3,3,3,1] [2,2,2,1,1,1,1,1,1,1] = (-18 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4368x8170 : directEndpoint [5,4,4] [2,2,2,1,1,1,1,1,1,1] = (18 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node102672x130728 : directEndpoint [5,4,4,3,1] [4,2,2,2,1,1,1,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1],-18),([5,3,2,2,1],90),([5,4,2,1,1],-90),([5,4,4],18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6436x8170,node6800x8170,node7440x8170,node4368x8170,by simp⟩

theorem node3838224x4183312 : directEndpoint [5,4,4,3,2,2,1,1] [5,4,2,2,2,1,1,1,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,1],144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node102672x130728,by simp⟩

theorem node3285120x4183312 : directEndpoint [8,6,4,3,1] [5,4,2,2,2,1,1,1,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,1],144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node102672x130728,by simp⟩

theorem node122822784x133866000 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,4,2,2,2,1,1,1,1,1,1,1] = (288 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-144),([8,6,4,3,1],-144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4183312,node3285120x4183312,by simp⟩

theorem pass133866000 : sourceCheck [5,5,4,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133866000]
  decide +kernel

theorem node3838224x4188432 : directEndpoint [5,4,4,3,2,2,1,1] [5,4,3,2,1,1,1,1,1,1,1,1] = (128 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4188432 : directEndpoint [8,6,4,3,1] [5,4,3,2,1,1,1,1,1,1,1,1] = (128 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134029840 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,4,3,2,1,1,1,1,1,1,1,1] = (-256 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],128),([8,6,4,3,1],128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4188432,node3285120x4188432,by simp⟩

theorem pass134029840 : sourceCheck [5,5,4,3,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134029840]
  decide +kernel

theorem node3838224x4147472 : directEndpoint [5,4,4,3,2,2,1,1] [5,4,3,3,2,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x4147472 : directEndpoint [8,6,4,3,1] [5,4,3,3,2,1,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x132719120 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,4,3,3,2,1,1,1,1,1] = (-16 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],8),([8,6,4,3,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4147472,node3285120x4147472,by simp⟩

theorem pass132719120 : sourceCheck [5,5,4,3,3,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132719120]
  decide +kernel

theorem node3838224x3819792 : directEndpoint [5,4,4,3,2,2,1,1] [5,4,3,3,3,2,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3285120x3819792 : directEndpoint [8,6,4,3,1] [5,4,3,3,3,2,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x122233360 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,4,3,3,3,2,1,1] = (8 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-4),([8,6,4,3,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3819792,node3285120x3819792,by simp⟩

theorem pass122233360 : sourceCheck [5,5,4,3,3,3,2,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x122233360]
  decide +kernel

theorem node102672x130952 : directEndpoint [5,4,4,3,1] [4,4,1,1,1,1,1,1,1,1,1] = (536 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x4190480 : directEndpoint [5,4,4,3,2,2,1,1] [5,4,4,1,1,1,1,1,1,1,1,1] = (-536 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,1],536)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node102672x130952,by simp⟩

theorem node3285120x4190480 : directEndpoint [8,6,4,3,1] [5,4,4,1,1,1,1,1,1,1,1,1] = (-536 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x134095376 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,4,4,1,1,1,1,1,1,1,1,1] = (1072 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-536),([8,6,4,3,1],-536)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4190480,node3285120x4190480,by simp⟩

theorem pass134095376 : sourceCheck [5,5,4,4,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134095376]
  decide +kernel

theorem node102672x129672 : directEndpoint [5,4,4,3,1] [4,4,2,2,1,1,1,1,1] = (-24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x4149520 : directEndpoint [5,4,4,3,2,2,1,1] [5,4,4,2,2,1,1,1,1,1] = (24 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,1],-24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node102672x129672,by simp⟩

theorem node3285120x4149520 : directEndpoint [8,6,4,3,1] [5,4,4,2,2,1,1,1,1,1] = (24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x132784656 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,4,4,2,2,1,1,1,1,1] = (-48 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],24),([8,6,4,3,1],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4149520,node3285120x4149520,by simp⟩

theorem pass132784656 : sourceCheck [5,5,4,4,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x132784656]
  decide +kernel

theorem node102672x109192 : directEndpoint [5,4,4,3,1] [4,4,2,2,2,2,1] = (-8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x3494160 : directEndpoint [5,4,4,3,2,2,1,1] [5,4,4,2,2,2,2,1] = (8 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node102672x109192,by simp⟩

theorem node3285120x3494160 : directEndpoint [8,6,4,3,1] [5,4,4,2,2,2,2,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x111813136 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,4,4,2,2,2,2,1] = (-16 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],8),([8,6,4,3,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3494160,node3285120x3494160,by simp⟩

theorem pass111813136 : sourceCheck [5,5,4,4,2,2,2,2,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x111813136]
  decide +kernel

theorem node102672x130184 : directEndpoint [5,4,4,3,1] [4,4,3,1,1,1,1,1,1] = (32 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x4165904 : directEndpoint [5,4,4,3,2,2,1,1] [5,4,4,3,1,1,1,1,1,1] = (-32 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,1],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node102672x130184,by simp⟩

theorem node3285120x4165904 : directEndpoint [8,6,4,3,1] [5,4,4,3,1,1,1,1,1,1] = (-32 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x133308944 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,4,4,3,1,1,1,1,1,1] = (64 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],-32),([8,6,4,3,1],-32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x4165904,node3285120x4165904,by simp⟩

theorem pass133308944 : sourceCheck [5,5,4,4,3,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x133308944]
  decide +kernel

theorem node102672x124040 : directEndpoint [5,4,4,3,1] [4,4,3,3,1,1,1] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x3969296 : directEndpoint [5,4,4,3,2,2,1,1] [5,4,4,3,3,1,1,1] = (4 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node102672x124040,by simp⟩

theorem node3285120x3969296 : directEndpoint [8,6,4,3,1] [5,4,4,3,3,1,1,1] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x127017488 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,4,4,3,3,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],4),([8,6,4,3,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3969296,node3285120x3969296,by simp⟩

theorem pass127017488 : sourceCheck [5,5,4,4,3,3,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x127017488]
  decide +kernel

theorem node102672x74888 : directEndpoint [5,4,4,3,1] [4,4,3,3,3] = (-4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x2396432 : directEndpoint [5,4,4,3,2,2,1,1] [5,4,4,3,3,3] = (4 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node102672x74888,by simp⟩

theorem node3285120x2396432 : directEndpoint [8,6,4,3,1] [5,4,4,3,3,3] = (4 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x76685840 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,4,4,3,3,3] = (-8 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],4),([8,6,4,3,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x2396432,node3285120x2396432,by simp⟩

theorem pass76685840 : sourceCheck [5,5,4,4,3,3,3] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x76685840]
  decide +kernel

theorem node102672x100488 : directEndpoint [5,4,4,3,1] [4,4,4,4,1] = (-24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3838224x3215632 : directEndpoint [5,4,4,3,2,2,1,1] [5,4,4,4,4,1] = (24 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,1],-24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node102672x100488,by simp⟩

theorem node3285120x3215632 : directEndpoint [8,6,4,3,1] [5,4,4,4,4,1] = (24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node122822784x102900240 : directEndpoint [8,6,4,3,2,2,1,1] [5,5,4,4,4,4,1] = (-48 : ℤ) := by
  refine certified_endpoint [([5,4,4,3,2,2,1,1],24),([8,6,4,3,1],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3838224x3215632,node3285120x3215632,by simp⟩

theorem pass102900240 : sourceCheck [5,5,4,4,4,4,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x102900240]
  decide +kernel


def rows60 : List (List ℕ) := [[5,4,4,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,4,2,2,1,1,1,1,1,1,1,1,1,1],[5,4,4,2,2,2,1,1,1,1,1,1,1,1],[5,4,4,2,2,2,2,1,1,1,1,1,1],[5,4,4,2,2,2,2,2,1,1,1,1],[5,4,4,2,2,2,2,2,2,1,1],[5,4,4,2,2,2,2,2,2,2],[5,4,4,3,1,1,1,1,1,1,1,1,1,1,1],[5,4,4,3,2,1,1,1,1,1,1,1,1,1],[5,4,4,3,2,2,1,1,1,1,1,1,1],[5,4,4,3,2,2,2,1,1,1,1,1],[5,4,4,3,2,2,2,2,1,1,1],[5,4,4,3,2,2,2,2,2,1],[5,4,4,3,3,1,1,1,1,1,1,1,1],[5,4,4,3,3,2,1,1,1,1,1,1],[5,4,4,3,3,2,2,1,1,1,1]]
theorem src60 : rows60.all sourceCheck = true := by
  simp only [rows60,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass134172944,by decide +kernel,pass133517584,by decide +kernel,pass123031824,by decide +kernel,pass134189328,by decide +kernel,pass133861648,by decide +kernel,pass128618768,by decide +kernel,pass133992720,by decide +kernel,pass131371280⟩
theorem norm60 : (rows60.map (sourceTerm 27 X)).sum = (45781382607207010283520000 : ℤ) := by decide +kernel
theorem pos60 : (rows60.map (finiteEnergyTerm 27 X true)).sum = (464586714768728738687420215296000 : ℤ) := by decide +kernel
theorem neg60 : (rows60.map (finiteEnergyTerm 27 X false)).sum = (486687394991551738827615252480000 : ℤ) := by decide +kernel

def rows61 : List (List ℕ) := [[5,4,4,3,3,2,2,2,1,1],[5,4,4,3,3,2,2,2,2],[5,4,4,3,3,3,1,1,1,1,1],[5,4,4,3,3,3,2,1,1,1],[5,4,4,3,3,3,2,2,1],[5,4,4,3,3,3,3,1,1],[5,4,4,3,3,3,3,2],[5,4,4,4,1,1,1,1,1,1,1,1,1,1],[5,4,4,4,2,1,1,1,1,1,1,1,1],[5,4,4,4,2,2,1,1,1,1,1,1],[5,4,4,4,2,2,2,1,1,1,1],[5,4,4,4,2,2,2,2,1,1],[5,4,4,4,2,2,2,2,2],[5,4,4,4,3,1,1,1,1,1,1,1],[5,4,4,4,3,2,1,1,1,1,1],[5,4,4,4,3,2,2,1,1,1]]
theorem src61 : rows61.all sourceCheck = true := by
  simp only [rows61,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass89428240,pass132419856,by decide +kernel,pass111448336,pass119836944,by decide +kernel,by decide +kernel,pass134025488,by decide +kernel,pass131404048,by decide +kernel,pass89461008,by decide +kernel,pass132714768,by decide +kernel⟩
theorem norm61 : (rows61.map (sourceTerm 27 X)).sum = (160140317689022987796480000 : ℤ) := by decide +kernel
theorem pos61 : (rows61.map (finiteEnergyTerm 27 X true)).sum = (32529411740892964268015124480000 : ℤ) := by decide +kernel
theorem neg61 : (rows61.map (finiteEnergyTerm 27 X false)).sum = (15609444853984044496854220800000 : ℤ) := by decide +kernel

def rows62 : List (List ℕ) := [[5,4,4,4,3,2,2,2,1],[5,4,4,4,3,3,1,1,1,1],[5,4,4,4,3,3,2,1,1],[5,4,4,4,3,3,2,2],[5,4,4,4,3,3,3,1],[5,4,4,4,4,1,1,1,1,1,1],[5,4,4,4,4,2,1,1,1,1],[5,4,4,4,4,2,2,1,1],[5,4,4,4,4,2,2,2],[5,4,4,4,4,3,1,1,1],[5,4,4,4,4,3,2,1],[5,4,4,4,4,3,3],[5,4,4,4,4,4,1,1],[5,4,4,4,4,4,2],[5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src62 : rows62.all sourceCheck = true := by
  simp only [rows62,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass111743248,by decide +kernel,pass122229008,by decide +kernel,by decide +kernel,pass133239056,by decide +kernel,pass122753296,by decide +kernel,pass126947600,by decide +kernel,pass76615952,by decide +kernel,pass85004560,by decide +kernel,by decide +kernel⟩
theorem norm62 : (rows62.map (sourceTerm 27 X)).sum = (141825449835457696788480000 : ℤ) := by decide +kernel
theorem pos62 : (rows62.map (finiteEnergyTerm 27 X true)).sum = (44341404345304838114212841304453120000 : ℤ) := by decide +kernel
theorem neg62 : (rows62.map (finiteEnergyTerm 27 X false)).sum = (44341341538947410741868167980216320000 : ℤ) := by decide +kernel

def rows63 : List (List ℕ) := [[5,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,5,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[5,5,2,2,2,2,1,1,1,1,1,1,1,1,1],[5,5,2,2,2,2,2,1,1,1,1,1,1,1],[5,5,2,2,2,2,2,2,1,1,1,1,1],[5,5,2,2,2,2,2,2,2,1,1,1],[5,5,2,2,2,2,2,2,2,2,1],[5,5,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,5,3,2,2,1,1,1,1,1,1,1,1,1,1],[5,5,3,2,2,2,1,1,1,1,1,1,1,1],[5,5,3,2,2,2,2,1,1,1,1,1,1],[5,5,3,2,2,2,2,2,1,1,1,1],[5,5,3,2,2,2,2,2,2,1,1],[5,5,3,2,2,2,2,2,2,2],[5,5,3,3,1,1,1,1,1,1,1,1,1,1,1]]
theorem src63 : rows63.all sourceCheck = true := by
  simp only [rows63,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass134212112,by decide +kernel,pass134130192,by decide +kernel,pass132819472,by decide +kernel,pass111847952,by decide +kernel,by decide +kernel,pass134173200,by decide +kernel,pass133517840,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm63 : (rows63.map (sourceTerm 27 X)).sum = (41214689799305272233984000 : ℤ) := by decide +kernel
theorem pos63 : (rows63.map (finiteEnergyTerm 27 X true)).sum = (297086728396880514508601722048512000 : ℤ) := by decide +kernel
theorem neg63 : (rows63.map (finiteEnergyTerm 27 X false)).sum = (296983693201693650192706642808832000 : ℤ) := by decide +kernel

def rows64 : List (List ℕ) := [[5,5,3,3,2,1,1,1,1,1,1,1,1,1],[5,5,3,3,2,2,1,1,1,1,1,1,1],[5,5,3,3,2,2,2,1,1,1,1,1],[5,5,3,3,2,2,2,2,1,1,1],[5,5,3,3,2,2,2,2,2,1],[5,5,3,3,3,1,1,1,1,1,1,1,1],[5,5,3,3,3,2,1,1,1,1,1,1],[5,5,3,3,3,2,2,1,1,1,1],[5,5,3,3,3,2,2,2,1,1],[5,5,3,3,3,2,2,2,2],[5,5,3,3,3,3,1,1,1,1,1],[5,5,3,3,3,3,2,1,1,1],[5,5,3,3,3,3,2,2,1],[5,5,3,3,3,3,3,1,1],[5,5,3,3,3,3,3,2],[5,5,4,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src64 : rows64.all sourceCheck = true := by decide +kernel
theorem norm64 : (rows64.map (sourceTerm 27 X)).sum = (13414242171282573164544000 : ℤ) := by decide +kernel
theorem pos64 : (rows64.map (finiteEnergyTerm 27 X true)).sum = (369744219459455347317178368000 : ℤ) := by decide +kernel
theorem neg64 : (rows64.map (finiteEnergyTerm 27 X false)).sum = (236071152189959817659056128000 : ℤ) := by decide +kernel

def rows65 : List (List ℕ) := [[5,5,4,2,1,1,1,1,1,1,1,1,1,1,1],[5,5,4,2,2,1,1,1,1,1,1,1,1,1],[5,5,4,2,2,2,1,1,1,1,1,1,1],[5,5,4,2,2,2,2,1,1,1,1,1],[5,5,4,2,2,2,2,2,1,1,1],[5,5,4,2,2,2,2,2,2,1],[5,5,4,3,1,1,1,1,1,1,1,1,1,1],[5,5,4,3,2,1,1,1,1,1,1,1,1],[5,5,4,3,2,2,1,1,1,1,1,1],[5,5,4,3,2,2,2,1,1,1,1],[5,5,4,3,2,2,2,2,1,1],[5,5,4,3,2,2,2,2,2],[5,5,4,3,3,1,1,1,1,1,1,1],[5,5,4,3,3,2,1,1,1,1,1],[5,5,4,3,3,2,2,1,1,1],[5,5,4,3,3,2,2,2,1]]
theorem src65 : rows65.all sourceCheck = true := by
  simp only [rows65,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass134193680,by decide +kernel,pass133866000,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass134029840,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass132719120,by decide +kernel,by decide +kernel⟩
theorem norm65 : (rows65.map (sourceTerm 27 X)).sum = (45091826225012858683392000 : ℤ) := by decide +kernel
theorem pos65 : (rows65.map (finiteEnergyTerm 27 X true)).sum = (108526266577561739284757643264000 : ℤ) := by decide +kernel
theorem neg65 : (rows65.map (finiteEnergyTerm 27 X false)).sum = (107245900841282892395475664896000 : ℤ) := by decide +kernel

def rows66 : List (List ℕ) := [[5,5,4,3,3,3,1,1,1,1],[5,5,4,3,3,3,2,1,1],[5,5,4,3,3,3,2,2],[5,5,4,3,3,3,3,1],[5,5,4,4,1,1,1,1,1,1,1,1,1],[5,5,4,4,2,1,1,1,1,1,1,1],[5,5,4,4,2,2,1,1,1,1,1],[5,5,4,4,2,2,2,1,1,1],[5,5,4,4,2,2,2,2,1],[5,5,4,4,3,1,1,1,1,1,1],[5,5,4,4,3,2,1,1,1,1],[5,5,4,4,3,2,2,1,1],[5,5,4,4,3,2,2,2],[5,5,4,4,3,3,1,1,1],[5,5,4,4,3,3,2,1],[5,5,4,4,3,3,3]]
theorem src66 : rows66.all sourceCheck = true := by
  simp only [rows66,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass122233360,by decide +kernel,by decide +kernel,pass134095376,by decide +kernel,pass132784656,by decide +kernel,pass111813136,pass133308944,by decide +kernel,by decide +kernel,by decide +kernel,pass127017488,by decide +kernel,pass76685840⟩
theorem norm66 : (rows66.map (sourceTerm 27 X)).sum = (67426491429310113644544000 : ℤ) := by decide +kernel
theorem pos66 : (rows66.map (finiteEnergyTerm 27 X true)).sum = (24830219918035000457994829824000 : ℤ) := by decide +kernel
theorem neg66 : (rows66.map (finiteEnergyTerm 27 X false)).sum = (24945544376084552935821410304000 : ℤ) := by decide +kernel

def rows67 : List (List ℕ) := [[5,5,4,4,4,1,1,1,1,1],[5,5,4,4,4,2,1,1,1],[5,5,4,4,4,2,2,1],[5,5,4,4,4,3,1,1],[5,5,4,4,4,3,2],[5,5,4,4,4,4,1],[5,5,5,1,1,1,1,1,1,1,1,1,1,1,1],[5,5,5,2,1,1,1,1,1,1,1,1,1,1],[5,5,5,2,2,1,1,1,1,1,1,1,1],[5,5,5,2,2,2,1,1,1,1,1,1],[5,5,5,2,2,2,2,1,1,1,1],[5,5,5,2,2,2,2,2,1,1],[5,5,5,2,2,2,2,2,2],[5,5,5,3,1,1,1,1,1,1,1,1,1],[5,5,5,3,2,1,1,1,1,1,1,1],[5,5,5,3,2,2,1,1,1,1,1]]
theorem src67 : rows67.all sourceCheck = true := by
  simp only [rows67,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass102900240,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm67 : (rows67.map (sourceTerm 27 X)).sum = (96072988072826942521344000 : ℤ) := by decide +kernel
theorem pos67 : (rows67.map (finiteEnergyTerm 27 X true)).sum = (1706555777237269056984001019904000 : ℤ) := by decide +kernel
theorem neg67 : (rows67.map (finiteEnergyTerm 27 X false)).sum = (1705992863015828540837852872704000 : ℤ) := by decide +kernel

def rows68 : List (List ℕ) := [[5,5,5,3,2,2,2,1,1,1],[5,5,5,3,2,2,2,2,1],[5,5,5,3,3,1,1,1,1,1,1],[5,5,5,3,3,2,1,1,1,1],[5,5,5,3,3,2,2,1,1],[5,5,5,3,3,2,2,2],[5,5,5,3,3,3,1,1,1],[5,5,5,3,3,3,2,1],[5,5,5,3,3,3,3],[5,5,5,4,1,1,1,1,1,1,1,1],[5,5,5,4,2,1,1,1,1,1,1],[5,5,5,4,2,2,1,1,1,1],[5,5,5,4,2,2,2,1,1],[5,5,5,4,2,2,2,2],[5,5,5,4,3,1,1,1,1,1],[5,5,5,4,3,2,1,1,1]]
theorem src68 : rows68.all sourceCheck = true := by decide +kernel
theorem norm68 : (rows68.map (sourceTerm 27 X)).sum = (12210769239666670632960000 : ℤ) := by decide +kernel
theorem pos68 : (rows68.map (finiteEnergyTerm 27 X true)).sum = (9079009398288014569832448000 : ℤ) := by decide +kernel
theorem neg68 : (rows68.map (finiteEnergyTerm 27 X false)).sum = (17322286863715833761169408000 : ℤ) := by decide +kernel

#print axioms neg68
end
end KiwiLean.S0047.FiniteAtlas27
