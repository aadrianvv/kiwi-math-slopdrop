import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree7

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node15018x16042 : directEndpoint [2,2,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1] = (-15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4010x4010 : directEndpoint [2,2,2,2,1,1,1,1] [2,2,2,2,1,1,1,1] = (11 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4068x4010 : directEndpoint [3,3,1,1,1,1,1,1] [2,2,2,2,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3748x4010 : directEndpoint [3,3,2,2,1,1] [2,2,2,2,1,1,1,1] = (9 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16036x16042 : directEndpoint [3,3,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1,1],11),([3,3,1,1,1,1,1,1],8),([3,3,2,2,1,1],9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4010x4010,node4068x4010,node3748x4010,by simp⟩

theorem node10916x16042 : directEndpoint [3,3,2,2,2,2] [2,2,2,2,2,1,1,1,1] = (-5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60068x64170 : directEndpoint [3,3,2,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-15),([3,3,2,2,1,1,1,1],-28),([3,3,2,2,2,2],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16042,node16036x16042,node10916x16042,by simp⟩

theorem node4072x4010 : directEndpoint [4,2,1,1,1,1,1,1] [2,2,2,2,1,1,1,1] = (-15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3752x4010 : directEndpoint [4,2,2,2,1,1] [2,2,2,2,1,1,1,1] = (-24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16040x16042 : directEndpoint [4,2,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1] = (50 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1,1],11),([4,2,1,1,1,1,1,1],-15),([4,2,2,2,1,1],-24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4010x4010,node4072x4010,node3752x4010,by simp⟩

theorem node10920x16042 : directEndpoint [4,2,2,2,2,2] [2,2,2,2,2,1,1,1,1] = (25 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60072x64170 : directEndpoint [4,2,2,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-15),([4,2,2,2,1,1,1,1],50),([4,2,2,2,2,2],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16042,node16040x16042,node10920x16042,by simp⟩

theorem node3976x4010 : directEndpoint [4,4,1,1,1,1] [2,2,2,2,1,1,1,1] = (21 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16264x16042 : directEndpoint [4,4,1,1,1,1,1,1] [2,2,2,2,2,1,1,1,1] = (-44 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],8),([4,2,1,1,1,1,1,1],-15),([4,4,1,1,1,1],21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x4010,node4072x4010,node3976x4010,by simp⟩

theorem node2696x4010 : directEndpoint [4,4,2,2] [2,2,2,2,1,1,1,1] = (16 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14984x16042 : directEndpoint [4,4,2,2,1,1] [2,2,2,2,2,1,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1],9),([4,2,2,2,1,1],-24),([4,4,1,1,1,1],21),([4,4,2,2],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3748x4010,node3752x4010,node3976x4010,node2696x4010,by simp⟩

theorem node64136x64170 : directEndpoint [4,4,2,2,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (192 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],-28),([4,2,2,2,1,1,1,1],50),([4,4,1,1,1,1,1,1],-44),([4,4,2,2,1,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x16042,node16040x16042,node16264x16042,node14984x16042,by simp⟩

theorem node2724x4010 : directEndpoint [3,3,2,2,2] [2,2,2,2,1,1,1,1] = (8 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2728x4010 : directEndpoint [4,2,2,2,2] [2,2,2,2,1,1,1,1] = (-3 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3720x4010 : directEndpoint [4,4,2,1,1] [2,2,2,2,1,1,1,1] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10888x16042 : directEndpoint [4,4,2,2,2] [2,2,2,2,2,1,1,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2],8),([4,2,2,2,2],-3),([4,4,2,1,1],15),([4,4,2,2],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2724x4010,node2728x4010,node3720x4010,node2696x4010,by simp⟩

theorem node43656x64170 : directEndpoint [4,4,2,2,2,2] [2,2,2,2,2,2,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],-5),([4,2,2,2,2,2],25),([4,4,2,2,1,1],-70),([4,4,2,2,2],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x16042,node10920x16042,node14984x16042,node10888x16042,by simp⟩

theorem node240264x256682 : directEndpoint [4,4,2,2,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-420 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],48),([4,2,2,2,2,2,1,1],-90),([4,4,2,2,1,1,1,1],192),([4,4,2,2,2,2],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x64170,node60072x64170,node64136x64170,node43656x64170,by simp⟩

theorem node4080x4010 : directEndpoint [5,1,1,1,1,1,1,1] [2,2,2,2,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3984x4010 : directEndpoint [5,3,1,1,1,1] [2,2,2,2,1,1,1,1] = (12 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16272x16042 : directEndpoint [5,3,1,1,1,1,1,1] [2,2,2,2,2,1,1,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],8),([5,1,1,1,1,1,1,1],-6),([5,3,1,1,1,1],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x4010,node4080x4010,node3984x4010,by simp⟩

theorem node14992x16042 : directEndpoint [5,3,2,2,1,1] [2,2,2,2,2,1,1,1,1] = (-18 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64144x64170 : directEndpoint [5,3,2,2,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],-28),([5,3,1,1,1,1,1,1],-10),([5,3,2,2,1,1],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x16042,node16272x16042,node14992x16042,by simp⟩

theorem node10896x16042 : directEndpoint [5,3,2,2,2] [2,2,2,2,2,1,1,1,1] = (35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43664x64170 : directEndpoint [5,3,2,2,2,2] [2,2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],-5),([5,3,2,2,1,1],-18),([5,3,2,2,2],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x16042,node14992x16042,node10896x16042,by simp⟩

theorem node240272x256682 : directEndpoint [5,3,2,2,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],48),([5,3,2,2,1,1,1,1],0),([5,3,2,2,2,2],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x64170,node64144x64170,node43664x64170,by simp⟩

theorem node15888x16042 : directEndpoint [5,5,1,1,1,1] [2,2,2,2,2,1,1,1,1] = (-6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65040x64170 : directEndpoint [5,5,1,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1,1],-44),([5,3,1,1,1,1,1,1],-10),([5,5,1,1,1,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16264x16042,node16272x16042,node15888x16042,by simp⟩

theorem node10768x16042 : directEndpoint [5,5,2,2] [2,2,2,2,2,1,1,1,1] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59920x64170 : directEndpoint [5,5,2,2,1,1] [2,2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1],-70),([5,3,2,2,1,1],-18),([5,5,1,1,1,1],-6),([5,5,2,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14984x16042,node14992x16042,node15888x16042,node10768x16042,by simp⟩

theorem node256528x256682 : directEndpoint [5,5,2,2,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1,1,1],192),([5,3,2,2,1,1,1,1],0),([5,5,1,1,1,1,1,1],40),([5,5,2,2,1,1],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64136x64170,node64144x64170,node65040x64170,node59920x64170,by simp⟩

theorem node14864x16042 : directEndpoint [5,5,2,1,1] [2,2,2,2,2,1,1,1,1] = (-35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43536x64170 : directEndpoint [5,5,2,2,2] [2,2,2,2,2,2,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],-10),([5,3,2,2,2],35),([5,5,2,1,1],-35),([5,5,2,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x16042,node10896x16042,node14864x16042,node10768x16042,by simp⟩

theorem node174608x256682 : directEndpoint [5,5,2,2,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2],90),([5,3,2,2,2,2],48),([5,5,2,2,1,1],48),([5,5,2,2,2],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43656x64170,node43664x64170,node59920x64170,node43536x64170,by simp⟩

theorem node961040x1026730 : directEndpoint [5,5,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (700 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1,1],-420),([5,3,2,2,2,2,1,1],0),([5,5,2,2,1,1,1,1],-280),([5,5,2,2,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240264x256682,node240272x256682,node256528x256682,node174608x256682,by simp⟩

theorem node16288x16042 : directEndpoint [6,2,1,1,1,1,1,1] [2,2,2,2,2,1,1,1,1] = (-35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15008x16042 : directEndpoint [6,2,2,2,1,1] [2,2,2,2,2,1,1,1,1] = (-65 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64160x64170 : directEndpoint [6,2,2,2,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (150 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,1,1,1,1],50),([6,2,1,1,1,1,1,1],-35),([6,2,2,2,1,1],-65)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16040x16042,node16288x16042,node15008x16042,by simp⟩

theorem node10912x16042 : directEndpoint [6,2,2,2,2] [2,2,2,2,2,1,1,1,1] = (6 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43680x64170 : directEndpoint [6,2,2,2,2,2] [2,2,2,2,2,2,1,1,1,1] = (96 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2],25),([6,2,2,2,1,1],-65),([6,2,2,2,2],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10920x16042,node15008x16042,node10912x16042,by simp⟩

theorem node240288x256682 : directEndpoint [6,2,2,2,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-336 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1,1],-90),([6,2,2,2,1,1,1,1],150),([6,2,2,2,2,2],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60072x64170,node64160x64170,node43680x64170,by simp⟩

theorem node15904x16042 : directEndpoint [6,4,1,1,1,1] [2,2,2,2,2,1,1,1,1] = (65 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65056x64170 : directEndpoint [6,4,1,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1,1],-44),([6,2,1,1,1,1,1,1],-35),([6,4,1,1,1,1],65)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16264x16042,node16288x16042,node15904x16042,by simp⟩

theorem node10784x16042 : directEndpoint [6,4,2,2] [2,2,2,2,2,1,1,1,1] = (70 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59936x64170 : directEndpoint [6,4,2,2,1,1] [2,2,2,2,2,2,1,1,1,1] = (-270 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1],-70),([6,2,2,2,1,1],-65),([6,4,1,1,1,1],65),([6,4,2,2],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14984x16042,node15008x16042,node15904x16042,node10784x16042,by simp⟩

theorem node256544x256682 : directEndpoint [6,4,2,2,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (756 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1,1,1],192),([6,2,2,2,1,1,1,1],150),([6,4,1,1,1,1,1,1],-144),([6,4,2,2,1,1],-270)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64136x64170,node64160x64170,node65056x64170,node59936x64170,by simp⟩

theorem node14880x16042 : directEndpoint [6,4,2,1,1] [2,2,2,2,2,1,1,1,1] = (18 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43552x64170 : directEndpoint [6,4,2,2,2] [2,2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],-10),([6,2,2,2,2],6),([6,4,2,1,1],18),([6,4,2,2],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x16042,node10912x16042,node14880x16042,node10784x16042,by simp⟩

theorem node174624x256682 : directEndpoint [6,4,2,2,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (504 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2],90),([6,2,2,2,2,2],96),([6,4,2,2,1,1],-270),([6,4,2,2,2],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43656x64170,node43680x64170,node59936x64170,node43552x64170,by simp⟩

theorem node961056x1026730 : directEndpoint [6,4,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-2016 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1,1],-420),([6,2,2,2,2,2,1,1],-336),([6,4,2,2,1,1,1,1],756),([6,4,2,2,2,2],504)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240264x256682,node240288x256682,node256544x256682,node174624x256682,by simp⟩

theorem node14368x16042 : directEndpoint [6,6,1,1] [2,2,2,2,2,1,1,1,1] = (-25 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63520x64170 : directEndpoint [6,6,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (96 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1],-6),([6,4,1,1,1,1],65),([6,6,1,1],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15888x16042,node15904x16042,node14368x16042,by simp⟩

theorem node260128x256682 : directEndpoint [6,6,1,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1,1],40),([6,4,1,1,1,1,1,1],-144),([6,6,1,1,1,1],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65040x64170,node65056x64170,node63520x64170,by simp⟩

theorem node10272x16042 : directEndpoint [6,6,2] [2,2,2,2,2,1,1,1,1] = (5 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43040x64170 : directEndpoint [6,6,2,2] [2,2,2,2,2,2,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([5,5,2,2],10),([6,4,2,2],70),([6,6,1,1],-25),([6,6,2],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10768x16042,node10784x16042,node14368x16042,node10272x16042,by simp⟩

theorem node239648x256682 : directEndpoint [6,6,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-504 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,1,1],48),([6,4,2,2,1,1],-270),([6,6,1,1,1,1],96),([6,6,2,2],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59920x64170,node59936x64170,node63520x64170,node43040x64170,by simp⟩

theorem node1026080x1026730 : directEndpoint [6,6,2,2,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (1820 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,1,1,1,1],-280),([6,4,2,2,1,1,1,1],756),([6,6,1,1,1,1,1,1],-280),([6,6,2,2,1,1],-504)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node256528x256682,node256544x256682,node260128x256682,node239648x256682,by simp⟩

theorem node59424x64170 : directEndpoint [6,6,2,1,1] [2,2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1],-35),([6,4,2,1,1],18),([6,6,2],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14864x16042,node14880x16042,node10272x16042,by simp⟩

theorem node174112x256682 : directEndpoint [6,6,2,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],90),([6,4,2,2,2],48),([6,6,2,1,1],48),([6,6,2,2],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x64170,node43552x64170,node59424x64170,node43040x64170,by simp⟩

theorem node698400x1026730 : directEndpoint [6,6,2,2,2,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (1008 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,2],0),([6,4,2,2,2,2],504),([6,6,2,2,1,1],-504),([6,6,2,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174608x256682,node174624x256682,node239648x256682,node174112x256682,by simp⟩

theorem node3844128x4106922 : directEndpoint [6,6,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-5544 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,2,1,1],700),([6,4,2,2,2,2,1,1],-2016),([6,6,2,2,1,1,1,1],1820),([6,6,2,2,2,2],1008)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node961040x1026730,node961056x1026730,node1026080x1026730,node698400x1026730,by simp⟩

theorem node16000x16042 : directEndpoint [8,2,1,1,1,1] [2,2,2,2,2,1,1,1,1] = (35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65152x64170 : directEndpoint [8,2,1,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([6,2,1,1,1,1,1,1],-35),([8,2,1,1,1,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16288x16042,node16000x16042,by simp⟩

theorem node10880x16042 : directEndpoint [8,2,2,2] [2,2,2,2,2,1,1,1,1] = (44 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60032x64170 : directEndpoint [8,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,1,1],-65),([8,2,1,1,1,1],35),([8,2,2,2],44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15008x16042,node16000x16042,node10880x16042,by simp⟩

theorem node256640x256682 : directEndpoint [8,2,2,2,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (364 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,1,1,1,1],150),([8,2,1,1,1,1,1,1],-70),([8,2,2,2,1,1],-144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64160x64170,node65152x64170,node60032x64170,by simp⟩

theorem node14976x16042 : directEndpoint [8,2,2,1,1] [2,2,2,2,2,1,1,1,1] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43648x64170 : directEndpoint [8,2,2,2,2] [2,2,2,2,2,2,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2],6),([8,2,2,1,1],10),([8,2,2,2],44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10912x16042,node14976x16042,node10880x16042,by simp⟩

theorem node174720x256682 : directEndpoint [8,2,2,2,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,2],96),([8,2,2,2,1,1],-144),([8,2,2,2,2],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43680x64170,node60032x64170,node43648x64170,by simp⟩

theorem node961152x1026730 : directEndpoint [8,2,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-980 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,2,1,1],-336),([8,2,2,2,1,1,1,1],364),([8,2,2,2,2,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240288x256682,node256640x256682,node174720x256682,by simp⟩

theorem node14464x16042 : directEndpoint [8,4,1,1] [2,2,2,2,2,1,1,1,1] = (-50 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63616x64170 : directEndpoint [8,4,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (150 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1,1],65),([8,2,1,1,1,1],35),([8,4,1,1],-50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15904x16042,node16000x16042,node14464x16042,by simp⟩

theorem node260224x256682 : directEndpoint [8,4,1,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-364 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1,1,1,1],-144),([8,2,1,1,1,1,1,1],-70),([8,4,1,1,1,1],150)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65056x64170,node65152x64170,node63616x64170,by simp⟩

theorem node10368x16042 : directEndpoint [8,4,2] [2,2,2,2,2,1,1,1,1] = (28 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43136x64170 : directEndpoint [8,4,2,2] [2,2,2,2,2,2,1,1,1,1] = (192 : ℤ) := by
  refine certified_endpoint [([6,4,2,2],70),([8,2,2,2],44),([8,4,1,1],-50),([8,4,2],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10784x16042,node10880x16042,node14464x16042,node10368x16042,by simp⟩

theorem node239744x256682 : directEndpoint [8,4,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-756 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,1,1],-270),([8,2,2,2,1,1],-144),([8,4,1,1,1,1],150),([8,4,2,2],192)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59936x64170,node60032x64170,node63616x64170,node43136x64170,by simp⟩

theorem node1026176x1026730 : directEndpoint [8,4,2,2,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (2240 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,1,1,1,1],756),([8,2,2,2,1,1,1,1],364),([8,4,1,1,1,1,1,1],-364),([8,4,2,2,1,1],-756)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node256544x256682,node256640x256682,node260224x256682,node239744x256682,by simp⟩

theorem node59520x64170 : directEndpoint [8,4,2,1,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1],18),([8,2,2,1,1],10),([8,4,2],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14880x16042,node14976x16042,node10368x16042,by simp⟩

theorem node174208x256682 : directEndpoint [8,4,2,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2],48),([8,2,2,2,2],40),([8,4,2,1,1],0),([8,4,2,2],192)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43552x64170,node43648x64170,node59520x64170,node43136x64170,by simp⟩

theorem node698496x1026730 : directEndpoint [8,4,2,2,2,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (1820 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2,2],504),([8,2,2,2,2,2],280),([8,4,2,2,1,1],-756),([8,4,2,2,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174624x256682,node174720x256682,node239744x256682,node174208x256682,by simp⟩

theorem node3844224x4106922 : directEndpoint [8,4,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-7056 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2,2,1,1],-2016),([8,2,2,2,2,2,1,1],-980),([8,4,2,2,1,1,1,1],2240),([8,4,2,2,2,2],1820)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node961056x1026730,node961152x1026730,node1026176x1026730,node698496x1026730,by simp⟩

theorem node57472x64170 : directEndpoint [8,6,1,1] [2,2,2,2,2,2,1,1,1,1] = (-90 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node254080x256682 : directEndpoint [8,6,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (336 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1,1],96),([8,4,1,1,1,1],150),([8,6,1,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63520x64170,node63616x64170,node57472x64170,by simp⟩

theorem node1040512x1026730 : directEndpoint [8,6,1,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-980 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1,1,1,1],-280),([8,4,1,1,1,1,1,1],-364),([8,6,1,1,1,1],336)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node260128x256682,node260224x256682,node254080x256682,by simp⟩

theorem node41088x64170 : directEndpoint [8,6,2] [2,2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node172160x256682 : directEndpoint [8,6,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([6,6,2,2],90),([8,4,2,2],192),([8,6,1,1],-90),([8,6,2],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43040x64170,node43136x64170,node57472x64170,node41088x64170,by simp⟩

theorem node958592x1026730 : directEndpoint [8,6,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-2016 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,1,1],-504),([8,4,2,2,1,1],-756),([8,6,1,1,1,1],336),([8,6,2,2],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239648x256682,node239744x256682,node254080x256682,node172160x256682,by simp⟩

theorem node4104320x4106922 : directEndpoint [8,6,2,2,1,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (7056 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,1,1,1,1],1820),([8,4,2,2,1,1,1,1],2240),([8,6,1,1,1,1,1,1],-980),([8,6,2,2,1,1],-2016)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1026080x1026730,node1026176x1026730,node1040512x1026730,node958592x1026730,by simp⟩

theorem node237696x256682 : directEndpoint [8,6,2,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1],48),([8,4,2,1,1],0),([8,6,2],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59424x64170,node59520x64170,node41088x64170,by simp⟩

theorem node696448x1026730 : directEndpoint [8,6,2,2,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (700 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2],0),([8,4,2,2,2],280),([8,6,2,1,1],0),([8,6,2,2],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174112x256682,node174208x256682,node237696x256682,node172160x256682,by simp⟩

theorem node2793600x4106922 : directEndpoint [8,6,2,2,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (5544 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2,2],1008),([8,4,2,2,2,2],1820),([8,6,2,2,1,1],-2016),([8,6,2,2,2],700)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node698400x1026730,node698496x1026730,node958592x1026730,node696448x1026730,by simp⟩

theorem node15376512x16427690 : directEndpoint [8,6,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-25200 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2,2,1,1],-5544),([8,4,2,2,2,2,1,1],-7056),([8,6,2,2,1,1,1,1],7056),([8,6,2,2,2,2],5544)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3844128x4106922,node3844224x4106922,node4104320x4106922,node2793600x4106922,by simp⟩

theorem node122822784x131421524 : directEndpoint [8,6,4,3,2,2,1,1] [3,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (25200 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2,2,1,1],-25200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15376512x16427690,by simp⟩

theorem pass131421524 : sourceCheck [3,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x131421524]
  decide +kernel

theorem node15018x10922 : directEndpoint [2,2,2,2,2,2,1,1] [2,2,2,2,2,2,2] = (-35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4010x2730 : directEndpoint [2,2,2,2,1,1,1,1] [2,2,2,2,2,2] = (15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node4068x2730 : directEndpoint [3,3,1,1,1,1,1,1] [2,2,2,2,2,2] = (24 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3748x2730 : directEndpoint [3,3,2,2,1,1] [2,2,2,2,2,2] = (45 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16036x10922 : directEndpoint [3,3,2,2,1,1,1,1] [2,2,2,2,2,2,2] = (-84 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1,1],15),([3,3,1,1,1,1,1,1],24),([3,3,2,2,1,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4010x2730,node4068x2730,node3748x2730,by simp⟩

theorem node10916x10922 : directEndpoint [3,3,2,2,2,2] [2,2,2,2,2,2,2] = (-105 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60068x43690 : directEndpoint [3,3,2,2,2,2,1,1] [2,2,2,2,2,2,2,2] = (224 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-35),([3,3,2,2,1,1,1,1],-84),([3,3,2,2,2,2],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x10922,node16036x10922,node10916x10922,by simp⟩

theorem node4072x2730 : directEndpoint [4,2,1,1,1,1,1,1] [2,2,2,2,2,2] = (-15 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3752x2730 : directEndpoint [4,2,2,2,1,1] [2,2,2,2,2,2] = (-40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16040x10922 : directEndpoint [4,2,2,2,1,1,1,1] [2,2,2,2,2,2,2] = (70 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1,1],15),([4,2,1,1,1,1,1,1],-15),([4,2,2,2,1,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4010x2730,node4072x2730,node3752x2730,by simp⟩

theorem node10920x10922 : directEndpoint [4,2,2,2,2,2] [2,2,2,2,2,2,2] = (105 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60072x43690 : directEndpoint [4,2,2,2,2,2,1,1] [2,2,2,2,2,2,2,2] = (-210 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-35),([4,2,2,2,1,1,1,1],70),([4,2,2,2,2,2],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x10922,node16040x10922,node10920x10922,by simp⟩

theorem node3976x2730 : directEndpoint [4,4,1,1,1,1] [2,2,2,2,2,2] = (45 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16264x10922 : directEndpoint [4,4,1,1,1,1,1,1] [2,2,2,2,2,2,2] = (-84 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],24),([4,2,1,1,1,1,1,1],-15),([4,4,1,1,1,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x2730,node4072x2730,node3976x2730,by simp⟩

theorem node2696x2730 : directEndpoint [4,4,2,2] [2,2,2,2,2,2] = (80 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14984x10922 : directEndpoint [4,4,2,2,1,1] [2,2,2,2,2,2,2] = (-210 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1],45),([4,2,2,2,1,1],-40),([4,4,1,1,1,1],45),([4,4,2,2],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3748x2730,node3752x2730,node3976x2730,node2696x2730,by simp⟩

theorem node64136x43690 : directEndpoint [4,4,2,2,1,1,1,1] [2,2,2,2,2,2,2,2] = (448 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],-84),([4,2,2,2,1,1,1,1],70),([4,4,1,1,1,1,1,1],-84),([4,4,2,2,1,1],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x10922,node16040x10922,node16264x10922,node14984x10922,by simp⟩

theorem node2724x2730 : directEndpoint [3,3,2,2,2] [2,2,2,2,2,2] = (-40 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node2728x2730 : directEndpoint [4,2,2,2,2] [2,2,2,2,2,2] = (45 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3720x2730 : directEndpoint [4,4,2,1,1] [2,2,2,2,2,2] = (-45 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10888x10922 : directEndpoint [4,4,2,2,2] [2,2,2,2,2,2,2] = (210 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2],-40),([4,2,2,2,2],45),([4,4,2,1,1],-45),([4,4,2,2],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2724x2730,node2728x2730,node3720x2730,node2696x2730,by simp⟩

theorem node43656x43690 : directEndpoint [4,4,2,2,2,2] [2,2,2,2,2,2,2,2] = (630 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],-105),([4,2,2,2,2,2],105),([4,4,2,2,1,1],-210),([4,4,2,2,2],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x10922,node10920x10922,node14984x10922,node10888x10922,by simp⟩

theorem node240264x174762 : directEndpoint [4,4,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,2] = (-1512 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],224),([4,2,2,2,2,2,1,1],-210),([4,4,2,2,1,1,1,1],448),([4,4,2,2,2,2],630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x43690,node60072x43690,node64136x43690,node43656x43690,by simp⟩

theorem node4080x2730 : directEndpoint [5,1,1,1,1,1,1,1] [2,2,2,2,2,2] = (10 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node3984x2730 : directEndpoint [5,3,1,1,1,1] [2,2,2,2,2,2] = (-36 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16272x10922 : directEndpoint [5,3,1,1,1,1,1,1] [2,2,2,2,2,2,2] = (70 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1,1],24),([5,1,1,1,1,1,1,1],10),([5,3,1,1,1,1],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4068x2730,node4080x2730,node3984x2730,by simp⟩

theorem node14992x10922 : directEndpoint [5,3,2,2,1,1] [2,2,2,2,2,2,2] = (126 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64144x43690 : directEndpoint [5,3,2,2,1,1,1,1] [2,2,2,2,2,2,2,2] = (-280 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],-84),([5,3,1,1,1,1,1,1],70),([5,3,2,2,1,1],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x10922,node16272x10922,node14992x10922,by simp⟩

theorem node10896x10922 : directEndpoint [5,3,2,2,2] [2,2,2,2,2,2,2] = (-105 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43664x43690 : directEndpoint [5,3,2,2,2,2] [2,2,2,2,2,2,2,2] = (-336 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],-105),([5,3,2,2,1,1],126),([5,3,2,2,2],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x10922,node14992x10922,node10896x10922,by simp⟩

theorem node240272x174762 : directEndpoint [5,3,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,2] = (840 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],224),([5,3,2,2,1,1,1,1],-280),([5,3,2,2,2,2],-336)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x43690,node64144x43690,node43664x43690,by simp⟩

theorem node15888x10922 : directEndpoint [5,5,1,1,1,1] [2,2,2,2,2,2,2] = (-126 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65040x43690 : directEndpoint [5,5,1,1,1,1,1,1] [2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1,1],-84),([5,3,1,1,1,1,1,1],70),([5,5,1,1,1,1],-126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16264x10922,node16272x10922,node15888x10922,by simp⟩

theorem node10768x10922 : directEndpoint [5,5,2,2] [2,2,2,2,2,2,2] = (-210 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59920x43690 : directEndpoint [5,5,2,2,1,1] [2,2,2,2,2,2,2,2] = (672 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1],-210),([5,3,2,2,1,1],126),([5,5,1,1,1,1],-126),([5,5,2,2],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14984x10922,node14992x10922,node15888x10922,node10768x10922,by simp⟩

theorem node256528x174762 : directEndpoint [5,5,2,2,1,1,1,1] [2,2,2,2,2,2,2,2,2] = (-1680 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1,1,1],448),([5,3,2,2,1,1,1,1],-280),([5,5,1,1,1,1,1,1],280),([5,5,2,2,1,1],672)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64136x43690,node64144x43690,node65040x43690,node59920x43690,by simp⟩

theorem node14864x10922 : directEndpoint [5,5,2,1,1] [2,2,2,2,2,2,2] = (105 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43536x43690 : directEndpoint [5,5,2,2,2] [2,2,2,2,2,2,2,2] = (-630 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],210),([5,3,2,2,2],-105),([5,5,2,1,1],105),([5,5,2,2],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x10922,node10896x10922,node14864x10922,node10768x10922,by simp⟩

theorem node174608x174762 : directEndpoint [5,5,2,2,2,2] [2,2,2,2,2,2,2,2,2] = (-2268 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2],630),([5,3,2,2,2,2],-336),([5,5,2,2,1,1],672),([5,5,2,2,2],-630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43656x43690,node43664x43690,node59920x43690,node43536x43690,by simp⟩

theorem node961040x699050 : directEndpoint [5,5,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,2,2] = (6300 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1,1],-1512),([5,3,2,2,2,2,1,1],840),([5,5,2,2,1,1,1,1],-1680),([5,5,2,2,2,2],-2268)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240264x174762,node240272x174762,node256528x174762,node174608x174762,by simp⟩

theorem node16288x10922 : directEndpoint [6,2,1,1,1,1,1,1] [2,2,2,2,2,2,2] = (-35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15008x10922 : directEndpoint [6,2,2,2,1,1] [2,2,2,2,2,2,2] = (-105 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64160x43690 : directEndpoint [6,2,2,2,1,1,1,1] [2,2,2,2,2,2,2,2] = (210 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,1,1,1,1],70),([6,2,1,1,1,1,1,1],-35),([6,2,2,2,1,1],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16040x10922,node16288x10922,node15008x10922,by simp⟩

theorem node10912x10922 : directEndpoint [6,2,2,2,2] [2,2,2,2,2,2,2] = (126 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43680x43690 : directEndpoint [6,2,2,2,2,2] [2,2,2,2,2,2,2,2] = (336 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2],105),([6,2,2,2,1,1],-105),([6,2,2,2,2],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10920x10922,node15008x10922,node10912x10922,by simp⟩

theorem node240288x174762 : directEndpoint [6,2,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,2] = (-756 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1,1],-210),([6,2,2,2,1,1,1,1],210),([6,2,2,2,2,2],336)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60072x43690,node64160x43690,node43680x43690,by simp⟩

theorem node15904x10922 : directEndpoint [6,4,1,1,1,1] [2,2,2,2,2,2,2] = (105 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65056x43690 : directEndpoint [6,4,1,1,1,1,1,1] [2,2,2,2,2,2,2,2] = (-224 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1,1],-84),([6,2,1,1,1,1,1,1],-35),([6,4,1,1,1,1],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16264x10922,node16288x10922,node15904x10922,by simp⟩

theorem node10784x10922 : directEndpoint [6,4,2,2] [2,2,2,2,2,2,2] = (210 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59936x43690 : directEndpoint [6,4,2,2,1,1] [2,2,2,2,2,2,2,2] = (-630 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1],-210),([6,2,2,2,1,1],-105),([6,4,1,1,1,1],105),([6,4,2,2],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14984x10922,node15008x10922,node15904x10922,node10784x10922,by simp⟩

theorem node256544x174762 : directEndpoint [6,4,2,2,1,1,1,1] [2,2,2,2,2,2,2,2,2] = (1512 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1,1,1],448),([6,2,2,2,1,1,1,1],210),([6,4,1,1,1,1,1,1],-224),([6,4,2,2,1,1],-630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64136x43690,node64160x43690,node65056x43690,node59936x43690,by simp⟩

theorem node14880x10922 : directEndpoint [6,4,2,1,1] [2,2,2,2,2,2,2] = (-126 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43552x43690 : directEndpoint [6,4,2,2,2] [2,2,2,2,2,2,2,2] = (672 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],210),([6,2,2,2,2],126),([6,4,2,1,1],-126),([6,4,2,2],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x10922,node10912x10922,node14880x10922,node10784x10922,by simp⟩

theorem node174624x174762 : directEndpoint [6,4,2,2,2,2] [2,2,2,2,2,2,2,2,2] = (2268 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2],630),([6,2,2,2,2,2],336),([6,4,2,2,1,1],-630),([6,4,2,2,2],672)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43656x43690,node43680x43690,node59936x43690,node43552x43690,by simp⟩

theorem node961056x699050 : directEndpoint [6,4,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,2,2] = (-6048 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1,1],-1512),([6,2,2,2,2,2,1,1],-756),([6,4,2,2,1,1,1,1],1512),([6,4,2,2,2,2],2268)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240264x174762,node240288x174762,node256544x174762,node174624x174762,by simp⟩

theorem node14368x10922 : directEndpoint [6,6,1,1] [2,2,2,2,2,2,2] = (-105 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63520x43690 : directEndpoint [6,6,1,1,1,1] [2,2,2,2,2,2,2,2] = (336 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1],-126),([6,4,1,1,1,1],105),([6,6,1,1],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15888x10922,node15904x10922,node14368x10922,by simp⟩

theorem node260128x174762 : directEndpoint [6,6,1,1,1,1,1,1] [2,2,2,2,2,2,2,2,2] = (-840 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1,1],280),([6,4,1,1,1,1,1,1],-224),([6,6,1,1,1,1],336)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65040x43690,node65056x43690,node63520x43690,by simp⟩

theorem node10272x10922 : directEndpoint [6,6,2] [2,2,2,2,2,2,2] = (105 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43040x43690 : directEndpoint [6,6,2,2] [2,2,2,2,2,2,2,2] = (630 : ℤ) := by
  refine certified_endpoint [([5,5,2,2],-210),([6,4,2,2],210),([6,6,1,1],-105),([6,6,2],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10768x10922,node10784x10922,node14368x10922,node10272x10922,by simp⟩

theorem node239648x174762 : directEndpoint [6,6,2,2,1,1] [2,2,2,2,2,2,2,2,2] = (-2268 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,1,1],672),([6,4,2,2,1,1],-630),([6,6,1,1,1,1],336),([6,6,2,2],630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59920x43690,node59936x43690,node63520x43690,node43040x43690,by simp⟩

theorem node1026080x699050 : directEndpoint [6,6,2,2,1,1,1,1] [2,2,2,2,2,2,2,2,2,2] = (6300 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,1,1,1,1],-1680),([6,4,2,2,1,1,1,1],1512),([6,6,1,1,1,1,1,1],-840),([6,6,2,2,1,1],-2268)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node256528x174762,node256544x174762,node260128x174762,node239648x174762,by simp⟩

theorem node59424x43690 : directEndpoint [6,6,2,1,1] [2,2,2,2,2,2,2,2] = (-336 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1],105),([6,4,2,1,1],-126),([6,6,2],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14864x10922,node14880x10922,node10272x10922,by simp⟩

theorem node174112x174762 : directEndpoint [6,6,2,2,2] [2,2,2,2,2,2,2,2,2] = (2268 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],-630),([6,4,2,2,2],672),([6,6,2,1,1],-336),([6,6,2,2],630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x43690,node43552x43690,node59424x43690,node43040x43690,by simp⟩

theorem node698400x699050 : directEndpoint [6,6,2,2,2,2] [2,2,2,2,2,2,2,2,2,2] = (9072 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,2],-2268),([6,4,2,2,2,2],2268),([6,6,2,2,1,1],-2268),([6,6,2,2,2],2268)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174608x174762,node174624x174762,node239648x174762,node174112x174762,by simp⟩

theorem node3844128x2796202 : directEndpoint [6,6,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,2] = (-27720 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,2,1,1],6300),([6,4,2,2,2,2,1,1],-6048),([6,6,2,2,1,1,1,1],6300),([6,6,2,2,2,2],9072)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node961040x699050,node961056x699050,node1026080x699050,node698400x699050,by simp⟩

theorem node16000x10922 : directEndpoint [8,2,1,1,1,1] [2,2,2,2,2,2,2] = (35 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65152x43690 : directEndpoint [8,2,1,1,1,1,1,1] [2,2,2,2,2,2,2,2] = (-70 : ℤ) := by
  refine certified_endpoint [([6,2,1,1,1,1,1,1],-35),([8,2,1,1,1,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16288x10922,node16000x10922,by simp⟩

theorem node10880x10922 : directEndpoint [8,2,2,2] [2,2,2,2,2,2,2] = (84 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60032x43690 : directEndpoint [8,2,2,2,1,1] [2,2,2,2,2,2,2,2] = (-224 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,1,1],-105),([8,2,1,1,1,1],35),([8,2,2,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15008x10922,node16000x10922,node10880x10922,by simp⟩

theorem node256640x174762 : directEndpoint [8,2,2,2,1,1,1,1] [2,2,2,2,2,2,2,2,2] = (504 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,1,1,1,1],210),([8,2,1,1,1,1,1,1],-70),([8,2,2,2,1,1],-224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64160x43690,node65152x43690,node60032x43690,by simp⟩

theorem node14976x10922 : directEndpoint [8,2,2,1,1] [2,2,2,2,2,2,2] = (-70 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43648x43690 : directEndpoint [8,2,2,2,2] [2,2,2,2,2,2,2,2] = (280 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2],126),([8,2,2,1,1],-70),([8,2,2,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10912x10922,node14976x10922,node10880x10922,by simp⟩

theorem node174720x174762 : directEndpoint [8,2,2,2,2,2] [2,2,2,2,2,2,2,2,2] = (840 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,2],336),([8,2,2,2,1,1],-224),([8,2,2,2,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43680x43690,node60032x43690,node43648x43690,by simp⟩

theorem node961152x699050 : directEndpoint [8,2,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,2,2] = (-2100 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,2,1,1],-756),([8,2,2,2,1,1,1,1],504),([8,2,2,2,2,2],840)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240288x174762,node256640x174762,node174720x174762,by simp⟩

theorem node14464x10922 : directEndpoint [8,4,1,1] [2,2,2,2,2,2,2] = (-70 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node63616x43690 : directEndpoint [8,4,1,1,1,1] [2,2,2,2,2,2,2,2] = (210 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1,1],105),([8,2,1,1,1,1],35),([8,4,1,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15904x10922,node16000x10922,node14464x10922,by simp⟩

theorem node260224x174762 : directEndpoint [8,4,1,1,1,1,1,1] [2,2,2,2,2,2,2,2,2] = (-504 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1,1,1,1],-224),([8,2,1,1,1,1,1,1],-70),([8,4,1,1,1,1],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65056x43690,node65152x43690,node63616x43690,by simp⟩

theorem node10368x10922 : directEndpoint [8,4,2] [2,2,2,2,2,2,2] = (84 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43136x43690 : directEndpoint [8,4,2,2] [2,2,2,2,2,2,2,2] = (448 : ℤ) := by
  refine certified_endpoint [([6,4,2,2],210),([8,2,2,2],84),([8,4,1,1],-70),([8,4,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10784x10922,node10880x10922,node14464x10922,node10368x10922,by simp⟩

theorem node239744x174762 : directEndpoint [8,4,2,2,1,1] [2,2,2,2,2,2,2,2,2] = (-1512 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,1,1],-630),([8,2,2,2,1,1],-224),([8,4,1,1,1,1],210),([8,4,2,2],448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59936x43690,node60032x43690,node63616x43690,node43136x43690,by simp⟩

theorem node1026176x699050 : directEndpoint [8,4,2,2,1,1,1,1] [2,2,2,2,2,2,2,2,2,2] = (4032 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,1,1,1,1],1512),([8,2,2,2,1,1,1,1],504),([8,4,1,1,1,1,1,1],-504),([8,4,2,2,1,1],-1512)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node256544x174762,node256640x174762,node260224x174762,node239744x174762,by simp⟩

theorem node59520x43690 : directEndpoint [8,4,2,1,1] [2,2,2,2,2,2,2,2] = (-280 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1],-126),([8,2,2,1,1],-70),([8,4,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14880x10922,node14976x10922,node10368x10922,by simp⟩

theorem node174208x174762 : directEndpoint [8,4,2,2,2] [2,2,2,2,2,2,2,2,2] = (1680 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2],672),([8,2,2,2,2],280),([8,4,2,1,1],-280),([8,4,2,2],448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43552x43690,node43648x43690,node59520x43690,node43136x43690,by simp⟩

theorem node698496x699050 : directEndpoint [8,4,2,2,2,2] [2,2,2,2,2,2,2,2,2,2] = (6300 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2,2],2268),([8,2,2,2,2,2],840),([8,4,2,2,1,1],-1512),([8,4,2,2,2],1680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174624x174762,node174720x174762,node239744x174762,node174208x174762,by simp⟩

theorem node3844224x2796202 : directEndpoint [8,4,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,2] = (-18480 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2,2,1,1],-6048),([8,2,2,2,2,2,1,1],-2100),([8,4,2,2,1,1,1,1],4032),([8,4,2,2,2,2],6300)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node961056x699050,node961152x699050,node1026176x699050,node698496x699050,by simp⟩

theorem node57472x43690 : directEndpoint [8,6,1,1] [2,2,2,2,2,2,2,2] = (-210 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node254080x174762 : directEndpoint [8,6,1,1,1,1] [2,2,2,2,2,2,2,2,2] = (756 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1,1],336),([8,4,1,1,1,1],210),([8,6,1,1],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63520x43690,node63616x43690,node57472x43690,by simp⟩

theorem node1040512x699050 : directEndpoint [8,6,1,1,1,1,1,1] [2,2,2,2,2,2,2,2,2,2] = (-2100 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1,1,1,1],-840),([8,4,1,1,1,1,1,1],-504),([8,6,1,1,1,1],756)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node260128x174762,node260224x174762,node254080x174762,by simp⟩

theorem node41088x43690 : directEndpoint [8,6,2] [2,2,2,2,2,2,2,2] = (224 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node172160x174762 : directEndpoint [8,6,2,2] [2,2,2,2,2,2,2,2,2] = (1512 : ℤ) := by
  refine certified_endpoint [([6,6,2,2],630),([8,4,2,2],448),([8,6,1,1],-210),([8,6,2],224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43040x43690,node43136x43690,node57472x43690,node41088x43690,by simp⟩

theorem node958592x699050 : directEndpoint [8,6,2,2,1,1] [2,2,2,2,2,2,2,2,2,2] = (-6048 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,1,1],-2268),([8,4,2,2,1,1],-1512),([8,6,1,1,1,1],756),([8,6,2,2],1512)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239648x174762,node239744x174762,node254080x174762,node172160x174762,by simp⟩

theorem node4104320x2796202 : directEndpoint [8,6,2,2,1,1,1,1] [2,2,2,2,2,2,2,2,2,2,2] = (18480 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,1,1,1,1],6300),([8,4,2,2,1,1,1,1],4032),([8,6,1,1,1,1,1,1],-2100),([8,6,2,2,1,1],-6048)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1026080x699050,node1026176x699050,node1040512x699050,node958592x699050,by simp⟩

theorem node237696x174762 : directEndpoint [8,6,2,1,1] [2,2,2,2,2,2,2,2,2] = (-840 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1],-336),([8,4,2,1,1],-280),([8,6,2],224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59424x43690,node59520x43690,node41088x43690,by simp⟩

theorem node696448x699050 : directEndpoint [8,6,2,2,2] [2,2,2,2,2,2,2,2,2,2] = (6300 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2],2268),([8,4,2,2,2],1680),([8,6,2,1,1],-840),([8,6,2,2],1512)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174112x174762,node174208x174762,node237696x174762,node172160x174762,by simp⟩

theorem node2793600x2796202 : directEndpoint [8,6,2,2,2,2] [2,2,2,2,2,2,2,2,2,2,2] = (27720 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2,2],9072),([8,4,2,2,2,2],6300),([8,6,2,2,1,1],-6048),([8,6,2,2,2],6300)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node698400x699050,node698496x699050,node958592x699050,node696448x699050,by simp⟩

theorem node15376512x11184810 : directEndpoint [8,6,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,2,2] = (-92400 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2,2,1,1],-27720),([8,4,2,2,2,2,1,1],-18480),([8,6,2,2,1,1,1,1],18480),([8,6,2,2,2,2],27720)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3844128x2796202,node3844224x2796202,node4104320x2796202,node2793600x2796202,by simp⟩

theorem node122822784x89478484 : directEndpoint [8,6,4,3,2,2,1,1] [3,2,2,2,2,2,2,2,2,2,2,2,2] = (92400 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2,2,1,1],-92400)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15376512x11184810,by simp⟩

theorem pass89478484 : sourceCheck [3,2,2,2,2,2,2,2,2,2,2,2,2] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x89478484]
  decide +kernel

theorem node120136x131066 : directEndpoint [4,3,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (29380 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32072x32766 : directEndpoint [4,3,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-20800 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32544x32766 : directEndpoint [6,3,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-4928 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node29984x32766 : directEndpoint [6,3,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-4212 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node128288x131066 : directEndpoint [6,3,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-11660 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1,1],-20800),([6,3,1,1,1,1,1,1],-4928),([6,3,2,2,1,1],-4212)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32072x32766,node32544x32766,node29984x32766,by simp⟩

theorem node87328x131066 : directEndpoint [6,3,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-4368 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node480544x524266 : directEndpoint [6,3,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (45408 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1,1],29380),([6,3,2,2,1,1,1,1],-11660),([6,3,2,2,2,2],-4368)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node120136x131066,node128288x131066,node87328x131066,by simp⟩

theorem node32640x32766 : directEndpoint [8,1,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31872x32766 : directEndpoint [8,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (5940 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node130176x131066 : directEndpoint [8,3,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-10868 : ℤ) := by
  refine certified_endpoint [([6,3,1,1,1,1,1,1],-4928),([8,1,1,1,1,1,1,1],0),([8,3,1,1,1,1],5940)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32544x32766,node32640x32766,node31872x32766,by simp⟩

theorem node119936x131066 : directEndpoint [8,3,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-21384 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node513152x524266 : directEndpoint [8,3,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (20592 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1,1,1,1],-11660),([8,3,1,1,1,1,1,1],-10868),([8,3,2,2,1,1],-21384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node128288x131066,node130176x131066,node119936x131066,by simp⟩

theorem node87168x131066 : directEndpoint [8,3,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-5928 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node349312x524266 : directEndpoint [8,3,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (11088 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2,2],-4368),([8,3,2,2,1,1],-21384),([8,3,2,2,2],-5928)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87328x131066,node119936x131066,node87168x131066,by simp⟩

theorem node1922176x2097066 : directEndpoint [8,3,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (13728 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,2,2,1,1],45408),([8,3,2,2,1,1,1,1],20592),([8,3,2,2,2,2],11088)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node480544x524266,node513152x524266,node349312x524266,by simp⟩

theorem node32392x32766 : directEndpoint [4,4,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-11232 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node32400x32766 : directEndpoint [5,3,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-17160 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31248x32766 : directEndpoint [5,5,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129552x131066 : directEndpoint [5,5,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-5928 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1,1],-11232),([5,3,2,1,1,1,1,1],-17160),([5,5,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32392x32766,node32400x32766,node31248x32766,by simp⟩

theorem node32416x32766 : directEndpoint [6,2,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-5940 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node31264x32766 : directEndpoint [6,4,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (4212 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129568x131066 : directEndpoint [6,4,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-21384 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1,1],-11232),([6,2,2,1,1,1,1,1],-5940),([6,4,2,1,1,1],4212)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32392x32766,node32416x32766,node31264x32766,by simp⟩

theorem node124960x131066 : directEndpoint [6,6,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-4368 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node518176x524266 : directEndpoint [6,6,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-11088 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1,1],-5928),([6,4,2,1,1,1,1,1],-21384),([6,6,2,1,1,1],-4368)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129552x131066,node129568x131066,node124960x131066,by simp⟩

theorem node31360x32766 : directEndpoint [8,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (4928 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node129664x131066 : directEndpoint [8,2,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-10868 : ℤ) := by
  refine certified_endpoint [([6,2,2,1,1,1,1,1],-5940),([8,1,1,1,1,1,1,1],0),([8,2,2,1,1,1],4928)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32416x32766,node32640x32766,node31360x32766,by simp⟩

theorem node125056x131066 : directEndpoint [8,4,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-11660 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node518272x524266 : directEndpoint [8,4,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-20592 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1,1,1,1],-21384),([8,2,2,1,1,1,1,1],-10868),([8,4,2,1,1,1],-11660)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node129568x131066,node129664x131066,node125056x131066,by simp⟩

theorem node106624x131066 : directEndpoint [8,6,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (29380 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node499840x524266 : directEndpoint [8,6,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-45408 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1,1],-4368),([8,4,2,1,1,1],-11660),([8,6,2,1],29380)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124960x131066,node125056x131066,node106624x131066,by simp⟩

theorem node2072704x2097066 : directEndpoint [8,6,2,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (13728 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1,1,1,1],-11088),([8,4,2,1,1,1,1,1],-20592),([8,6,2,1,1,1],-45408)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node518176x524266,node518272x524266,node499840x524266,by simp⟩

theorem node15376512x16776532 : directEndpoint [8,6,2,2,2,2,1,1] [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (27456 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,2,2,1,1],13728),([8,6,2,1,1,1,1,1],13728)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1922176x2097066,node2072704x2097066,by simp⟩

theorem node122822784x134212260 : directEndpoint [8,6,4,3,2,2,1,1] [3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-27456 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2,2,1,1],27456)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15376512x16776532,by simp⟩

theorem pass134212260 : sourceCheck [3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134212260]
  decide +kernel

#print axioms pass134212260
end
end KiwiLean.S0047.FiniteAtlas27
