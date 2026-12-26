import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree6

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node15018x16362 : directEndpoint [2,2,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-75 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4010x4090 : directEndpoint [2,2,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1] = (55 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4068x4090 : directEndpoint [3,3,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1] = (56 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3748x4090 : directEndpoint [3,3,2,2,1,1] [2,2,1,1,1,1,1,1,1,1] = (117 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16036x16362 : directEndpoint [3,3,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-228 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1,1],55),([3,3,1,1,1,1,1,1],56),([3,3,2,2,1,1],117)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4010x4090,node4068x4090,node3748x4090,by simp⟩

theorem node10916x16362 : directEndpoint [3,3,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (-81 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60068x65450 : directEndpoint [3,3,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (384 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-75),([3,3,2,2,1,1,1,1],-228),([3,3,2,2,2,2],-81)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16362,node16036x16362,node10916x16362,by simp⟩

theorem node4072x4090 : directEndpoint [4,2,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1] = (49 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3752x4090 : directEndpoint [4,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1] = (56 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16040x16362 : directEndpoint [4,2,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-50 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1,1],55),([4,2,1,1,1,1,1,1],49),([4,2,2,2,1,1],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4010x4090,node4072x4090,node3752x4090,by simp⟩

theorem node10920x16362 : directEndpoint [4,2,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (-7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60072x65450 : directEndpoint [4,2,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-18 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-75),([4,2,2,2,1,1,1,1],-50),([4,2,2,2,2,2],-7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16362,node16040x16362,node10920x16362,by simp⟩

theorem node3976x4090 : directEndpoint [4,4,1,1,1,1] [2,2,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16264x16362 : directEndpoint [4,4,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (28 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],56),([4,2,1,1,1,1,1,1],49),([4,4,1,1,1,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x4090,node4072x4090,node3976x4090,by simp⟩

theorem node2696x4090 : directEndpoint [4,4,2,2] [2,2,1,1,1,1,1,1,1,1] = (16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14984x16362 : directEndpoint [4,4,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1],117),([4,2,2,2,1,1],56),([4,4,1,1,1,1],-35),([4,4,2,2],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3748x4090,node3752x4090,node3976x4090,node2696x4090,by simp⟩

theorem node64136x65450 : directEndpoint [4,4,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (192 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],-228),([4,2,2,2,1,1,1,1],-50),([4,4,1,1,1,1,1,1],28),([4,4,2,2,1,1],-42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x16362,node16040x16362,node16264x16362,node14984x16362,by simp⟩

theorem node2724x4090 : directEndpoint [3,3,2,2,2] [2,2,1,1,1,1,1,1,1,1] = (56 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2728x4090 : directEndpoint [4,2,2,2,2] [2,2,1,1,1,1,1,1,1,1] = (29 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3720x4090 : directEndpoint [4,4,2,1,1] [2,2,1,1,1,1,1,1,1,1] = (-21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10888x16362 : directEndpoint [4,4,2,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2],56),([4,2,2,2,2],29),([4,4,2,1,1],-21),([4,4,2,2],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2724x4090,node2728x4090,node3720x4090,node2696x4090,by simp⟩

theorem node43656x65450 : directEndpoint [4,4,2,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],-81),([4,2,2,2,2,2],-7),([4,4,2,2,1,1],-42),([4,4,2,2,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x16362,node10920x16362,node14984x16362,node10888x16362,by simp⟩

theorem node240264x261802 : directEndpoint [4,4,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-720 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],384),([4,2,2,2,2,2,1,1],-18),([4,4,2,2,1,1,1,1],192),([4,4,2,2,2,2],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65450,node60072x65450,node64136x65450,node43656x65450,by simp⟩

theorem node4080x4090 : directEndpoint [5,1,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3984x4090 : directEndpoint [5,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1] = (-132 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16272x16362 : directEndpoint [5,3,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (182 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],56),([5,1,1,1,1,1,1,1],-6),([5,3,1,1,1,1],-132)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x4090,node4080x4090,node3984x4090,by simp⟩

theorem node14992x16362 : directEndpoint [5,3,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (270 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64144x65450 : directEndpoint [5,3,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-680 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],-228),([5,3,1,1,1,1,1,1],182),([5,3,2,2,1,1],270)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x16362,node16272x16362,node14992x16362,by simp⟩

theorem node10896x16362 : directEndpoint [5,3,2,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (175 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43664x65450 : directEndpoint [5,3,2,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (-176 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],-81),([5,3,2,2,1,1],270),([5,3,2,2,2],175)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x16362,node14992x16362,node10896x16362,by simp⟩

theorem node240272x261802 : directEndpoint [5,3,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (1240 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],384),([5,3,2,2,1,1,1,1],-680),([5,3,2,2,2,2],-176)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65450,node64144x65450,node43664x65450,by simp⟩

theorem node15888x16362 : directEndpoint [5,5,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-126 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65040x65450 : directEndpoint [5,5,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1,1],28),([5,3,1,1,1,1,1,1],182),([5,5,1,1,1,1],-126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16264x16362,node16272x16362,node15888x16362,by simp⟩

theorem node10768x16362 : directEndpoint [5,5,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (-10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59920x65450 : directEndpoint [5,5,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (448 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1],-42),([5,3,2,2,1,1],270),([5,5,1,1,1,1],-126),([5,5,2,2],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14984x16362,node14992x16362,node15888x16362,node10768x16362,by simp⟩

theorem node256528x261802 : directEndpoint [5,5,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1600 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1,1,1],192),([5,3,2,2,1,1,1,1],-680),([5,5,1,1,1,1,1,1],280),([5,5,2,2,1,1],448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64136x65450,node64144x65450,node65040x65450,node59920x65450,by simp⟩

theorem node14864x16362 : directEndpoint [5,5,2,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-175 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43536x65450 : directEndpoint [5,5,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (330 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],10),([5,3,2,2,2],175),([5,5,2,1,1],-175),([5,5,2,2],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x16362,node10896x16362,node14864x16362,node10768x16362,by simp⟩

theorem node174608x261802 : directEndpoint [5,5,2,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-420 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2],126),([5,3,2,2,2,2],-176),([5,5,2,2,1,1],448),([5,5,2,2,2],330)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43656x65450,node43664x65450,node59920x65450,node43536x65450,by simp⟩

theorem node961040x1047210 : directEndpoint [5,5,2,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (3980 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1,1],-720),([5,3,2,2,2,2,1,1],1240),([5,5,2,2,1,1,1,1],-1600),([5,5,2,2,2,2],-420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240264x261802,node240272x261802,node256528x261802,node174608x261802,by simp⟩

theorem node16288x16362 : directEndpoint [6,2,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (189 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15008x16362 : directEndpoint [6,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (231 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64160x65450 : directEndpoint [6,2,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-470 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,1,1,1,1],-50),([6,2,1,1,1,1,1,1],189),([6,2,2,2,1,1],231)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16040x16362,node16288x16362,node15008x16362,by simp⟩

theorem node10912x16362 : directEndpoint [6,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (126 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43680x65450 : directEndpoint [6,2,2,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2],-7),([6,2,2,2,1,1],231),([6,2,2,2,2],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10920x16362,node15008x16362,node10912x16362,by simp⟩

theorem node240288x261802 : directEndpoint [6,2,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (564 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1,1],-18),([6,2,2,2,1,1,1,1],-470),([6,2,2,2,2,2],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60072x65450,node64160x65450,node43680x65450,by simp⟩

theorem node15904x16362 : directEndpoint [6,4,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-231 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65056x65450 : directEndpoint [6,4,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (448 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1,1],28),([6,2,1,1,1,1,1,1],189),([6,4,1,1,1,1],-231)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16264x16362,node16288x16362,node15904x16362,by simp⟩

theorem node10784x16362 : directEndpoint [6,4,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (42 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59936x65450 : directEndpoint [6,4,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (378 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1],-42),([6,2,2,2,1,1],231),([6,4,1,1,1,1],-231),([6,4,2,2],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14984x16362,node15008x16362,node15904x16362,node10784x16362,by simp⟩

theorem node256544x261802 : directEndpoint [6,4,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1104 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1,1,1],192),([6,2,2,2,1,1,1,1],-470),([6,4,1,1,1,1,1,1],448),([6,4,2,2,1,1],378)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64136x65450,node64160x65450,node65056x65450,node59936x65450,by simp⟩

theorem node14880x16362 : directEndpoint [6,4,2,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-270 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43552x65450 : directEndpoint [6,4,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (448 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],10),([6,2,2,2,2],126),([6,4,2,1,1],-270),([6,4,2,2],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x16362,node10912x16362,node14880x16362,node10784x16362,by simp⟩

theorem node174624x261802 : directEndpoint [6,4,2,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2],126),([6,2,2,2,2,2],-112),([6,4,2,2,1,1],378),([6,4,2,2,2],448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43656x65450,node43680x65450,node59936x65450,node43552x65450,by simp⟩

theorem node961056x1047210 : directEndpoint [6,4,2,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (864 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1,1],-720),([6,2,2,2,2,2,1,1],564),([6,4,2,2,1,1,1,1],-1104),([6,4,2,2,2,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240264x261802,node240288x261802,node256544x261802,node174624x261802,by simp⟩

theorem node14368x16362 : directEndpoint [6,6,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (7 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63520x65450 : directEndpoint [6,6,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1],-126),([6,4,1,1,1,1],-231),([6,6,1,1],7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15888x16362,node15904x16362,node14368x16362,by simp⟩

theorem node260128x261802 : directEndpoint [6,6,1,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1,1],280),([6,4,1,1,1,1,1,1],448),([6,6,1,1,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65040x65450,node65056x65450,node63520x65450,by simp⟩

theorem node10272x16362 : directEndpoint [6,6,2] [2,2,2,1,1,1,1,1,1,1,1] = (81 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43040x65450 : directEndpoint [6,6,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([5,5,2,2],-10),([6,4,2,2],42),([6,6,1,1],7),([6,6,2],81)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10768x16362,node10784x16362,node14368x16362,node10272x16362,by simp⟩

theorem node239648x261802 : directEndpoint [6,6,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,1,1],448),([6,4,2,2,1,1],378),([6,6,1,1,1,1],-112),([6,6,2,2],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59920x65450,node59936x65450,node63520x65450,node43040x65450,by simp⟩

theorem node1026080x1047210 : directEndpoint [6,6,2,2,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (300 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,1,1,1,1],-1600),([6,4,2,2,1,1,1,1],-1104),([6,6,1,1,1,1,1,1],280),([6,6,2,2,1,1],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node256528x261802,node256544x261802,node260128x261802,node239648x261802,by simp⟩

theorem node59424x65450 : directEndpoint [6,6,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-176 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1],-175),([6,4,2,1,1],-270),([6,6,2],81)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14864x16362,node14880x16362,node10272x16362,by simp⟩

theorem node174112x261802 : directEndpoint [6,6,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],330),([6,4,2,2,2],448),([6,6,2,1,1],-176),([6,6,2,2],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x65450,node43552x65450,node59424x65450,node43040x65450,by simp⟩

theorem node698400x1047210 : directEndpoint [6,6,2,2,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1008 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,2],-420),([6,4,2,2,2,2],84),([6,6,2,2,1,1],-84),([6,6,2,2,2],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174608x261802,node174624x261802,node239648x261802,node174112x261802,by simp⟩

theorem node3844128x4188842 : directEndpoint [6,6,2,2,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-4424 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,2,1,1],3980),([6,4,2,2,2,2,1,1],864),([6,6,2,2,1,1,1,1],300),([6,6,2,2,2,2],1008)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node961040x1047210,node961056x1047210,node1026080x1047210,node698400x1047210,by simp⟩

theorem node16000x16362 : directEndpoint [8,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-189 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65152x65450 : directEndpoint [8,2,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (378 : ℤ) := by
  refine certified_endpoint [([6,2,1,1,1,1,1,1],189),([8,2,1,1,1,1],-189)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16288x16362,node16000x16362,by simp⟩

theorem node10880x16362 : directEndpoint [8,2,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60032x65450 : directEndpoint [8,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (448 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,1,1],231),([8,2,1,1,1,1],-189),([8,2,2,2],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15008x16362,node16000x16362,node10880x16362,by simp⟩

theorem node256640x261802 : directEndpoint [8,2,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1296 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,1,1,1,1],-470),([8,2,1,1,1,1,1,1],378),([8,2,2,2,1,1],448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64160x65450,node65152x65450,node60032x65450,by simp⟩

theorem node14976x16362 : directEndpoint [8,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-182 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43648x65450 : directEndpoint [8,2,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2],126),([8,2,2,1,1],-182),([8,2,2,2],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10912x16362,node14976x16362,node10880x16362,by simp⟩

theorem node174720x261802 : directEndpoint [8,2,2,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,2],-112),([8,2,2,2,1,1],448),([8,2,2,2,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43680x65450,node60032x65450,node43648x65450,by simp⟩

theorem node961152x1047210 : directEndpoint [8,2,2,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (2140 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,2,1,1],564),([8,2,2,2,1,1,1,1],-1296),([8,2,2,2,2,2],-280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240288x261802,node256640x261802,node174720x261802,by simp⟩

theorem node14464x16362 : directEndpoint [8,4,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (50 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63616x65450 : directEndpoint [8,4,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-470 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1,1],-231),([8,2,1,1,1,1],-189),([8,4,1,1],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15904x16362,node16000x16362,node14464x16362,by simp⟩

theorem node260224x261802 : directEndpoint [8,4,1,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (1296 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1,1,1,1],448),([8,2,1,1,1,1,1,1],378),([8,4,1,1,1,1],-470)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65056x65450,node65152x65450,node63616x65450,by simp⟩

theorem node10368x16362 : directEndpoint [8,4,2] [2,2,2,1,1,1,1,1,1,1,1] = (228 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43136x65450 : directEndpoint [8,4,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (192 : ℤ) := by
  refine certified_endpoint [([6,4,2,2],42),([8,2,2,2],-28),([8,4,1,1],50),([8,4,2],228)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10784x16362,node10880x16362,node14464x16362,node10368x16362,by simp⟩

theorem node239744x261802 : directEndpoint [8,4,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (1104 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,1,1],378),([8,2,2,2,1,1],448),([8,4,1,1,1,1],-470),([8,4,2,2],192)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59936x65450,node60032x65450,node63616x65450,node43136x65450,by simp⟩

theorem node1026176x1047210 : directEndpoint [8,4,2,2,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-4800 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,1,1,1,1],-1104),([8,2,2,2,1,1,1,1],-1296),([8,4,1,1,1,1,1,1],1296),([8,4,2,2,1,1],1104)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node256544x261802,node256640x261802,node260224x261802,node239744x261802,by simp⟩

theorem node59520x65450 : directEndpoint [8,4,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-680 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1],-270),([8,2,2,1,1],-182),([8,4,2],228)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14880x16362,node14976x16362,node10368x16362,by simp⟩

theorem node174208x261802 : directEndpoint [8,4,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (1600 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2],448),([8,2,2,2,2],280),([8,4,2,1,1],-680),([8,4,2,2],192)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43552x65450,node43648x65450,node59520x65450,node43136x65450,by simp⟩

theorem node698496x1047210 : directEndpoint [8,4,2,2,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (300 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2,2],84),([8,2,2,2,2,2],-280),([8,4,2,2,1,1],1104),([8,4,2,2,2],1600)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174624x261802,node174720x261802,node239744x261802,node174208x261802,by simp⟩

theorem node3844224x4188842 : directEndpoint [8,4,2,2,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (7504 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2,2,1,1],864),([8,2,2,2,2,2,1,1],2140),([8,4,2,2,1,1,1,1],-4800),([8,4,2,2,2,2],300)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node961056x1047210,node961152x1047210,node1026176x1047210,node698496x1047210,by simp⟩

theorem node57472x65450 : directEndpoint [8,6,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-18 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node254080x261802 : directEndpoint [8,6,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-564 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1,1],-112),([8,4,1,1,1,1],-470),([8,6,1,1],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63520x65450,node63616x65450,node57472x65450,by simp⟩

theorem node1040512x1047210 : directEndpoint [8,6,1,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (2140 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1,1,1,1],280),([8,4,1,1,1,1,1,1],1296),([8,6,1,1,1,1],-564)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node260128x261802,node260224x261802,node254080x261802,by simp⟩

theorem node41088x65450 : directEndpoint [8,6,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (384 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node172160x261802 : directEndpoint [8,6,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (720 : ℤ) := by
  refine certified_endpoint [([6,6,2,2],126),([8,4,2,2],192),([8,6,1,1],-18),([8,6,2],384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43040x65450,node43136x65450,node57472x65450,node41088x65450,by simp⟩

theorem node958592x1047210 : directEndpoint [8,6,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (864 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,1,1],-84),([8,4,2,2,1,1],1104),([8,6,1,1,1,1],-564),([8,6,2,2],720)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239648x261802,node239744x261802,node254080x261802,node172160x261802,by simp⟩

theorem node4104320x4188842 : directEndpoint [8,6,2,2,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-7504 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,1,1,1,1],300),([8,4,2,2,1,1,1,1],-4800),([8,6,1,1,1,1,1,1],2140),([8,6,2,2,1,1],864)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1026080x1047210,node1026176x1047210,node1040512x1047210,node958592x1047210,by simp⟩

theorem node237696x261802 : directEndpoint [8,6,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1240 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1],-176),([8,4,2,1,1],-680),([8,6,2],384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59424x65450,node59520x65450,node41088x65450,by simp⟩

theorem node696448x1047210 : directEndpoint [8,6,2,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (3980 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2],420),([8,4,2,2,2],1600),([8,6,2,1,1],-1240),([8,6,2,2],720)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174112x261802,node174208x261802,node237696x261802,node172160x261802,by simp⟩

theorem node2793600x4188842 : directEndpoint [8,6,2,2,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (4424 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2,2],1008),([8,4,2,2,2,2],300),([8,6,2,2,1,1],864),([8,6,2,2,2],3980)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node698400x1047210,node698496x1047210,node958592x1047210,node696448x1047210,by simp⟩

theorem node15376512x16755370 : directEndpoint [8,6,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (6160 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2,2,1,1],-4424),([8,4,2,2,2,2,1,1],7504),([8,6,2,2,1,1,1,1],-7504),([8,6,2,2,2,2],4424)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3844128x4188842,node3844224x4188842,node4104320x4188842,node2793600x4188842,by simp⟩

theorem node122822784x134042964 : directEndpoint [8,6,4,3,2,2,1,1] [3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-6160 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2,2,1,1],6160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15376512x16755370,by simp⟩

theorem pass134042964 : sourceCheck [3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134042964]
  decide +kernel

#print axioms pass134042964
end
end KiwiLean.S0047.FiniteAtlas27
