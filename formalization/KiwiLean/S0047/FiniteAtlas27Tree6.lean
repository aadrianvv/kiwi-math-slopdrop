import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteAtlas27Tree5

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas27
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node15018x16382 : directEndpoint [2,2,2,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-407 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node16036x16382 : directEndpoint [3,3,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-3564 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10916x16382 : directEndpoint [3,3,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1485 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60068x65530 : directEndpoint [3,3,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (5456 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-407),([3,3,2,2,1,1,1,1],-3564),([3,3,2,2,2,2],-1485)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16382,node16036x16382,node10916x16382,by simp⟩

theorem node16040x16382 : directEndpoint [4,2,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-3750 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node10920x16382 : directEndpoint [4,2,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1463 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60072x65530 : directEndpoint [4,2,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4806 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1,1],-407),([4,2,2,2,1,1,1,1],-3750),([4,2,2,2,2,2],-1463)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15018x16382,node16040x16382,node10920x16382,by simp⟩

theorem node16264x16382 : directEndpoint [4,4,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1596 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14984x16382 : directEndpoint [4,4,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-4158 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64136x65530 : directEndpoint [4,4,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (5568 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],-3564),([4,2,2,2,1,1,1,1],-3750),([4,4,1,1,1,1,1,1],-1596),([4,4,2,2,1,1],-4158)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x16382,node16040x16382,node16264x16382,node14984x16382,by simp⟩

theorem node10888x16382 : directEndpoint [4,4,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1650 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43656x65530 : directEndpoint [4,4,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (2530 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],-1485),([4,2,2,2,2,2],-1463),([4,4,2,2,1,1],-4158),([4,4,2,2,2],-1650)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x16382,node10920x16382,node14984x16382,node10888x16382,by simp⟩

theorem node240264x262122 : directEndpoint [4,4,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-8748 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],5456),([4,2,2,2,2,2,1,1],4806),([4,4,2,2,1,1,1,1],5568),([4,4,2,2,2,2],2530)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65530,node60072x65530,node64136x65530,node43656x65530,by simp⟩

theorem node16272x16382 : directEndpoint [5,3,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2618 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node14992x16382 : directEndpoint [5,3,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-5346 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64144x65530 : directEndpoint [5,3,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4400 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1,1],-3564),([5,3,1,1,1,1,1,1],-2618),([5,3,2,2,1,1],-5346)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16036x16382,node16272x16382,node14992x16382,by simp⟩

theorem node10896x16382 : directEndpoint [5,3,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1925 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43664x65530 : directEndpoint [5,3,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1936 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2],-1485),([5,3,2,2,1,1],-5346),([5,3,2,2,2],-1925)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10916x16382,node14992x16382,node10896x16382,by simp⟩

theorem node240272x262122 : directEndpoint [5,3,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-880 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1,1],5456),([5,3,2,2,1,1,1,1],4400),([5,3,2,2,2,2],1936)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60068x65530,node64144x65530,node43664x65530,by simp⟩

theorem node15888x16382 : directEndpoint [5,5,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (154 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65040x65530 : directEndpoint [5,5,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1176 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1,1],-1596),([5,3,1,1,1,1,1,1],-2618),([5,5,1,1,1,1],154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16264x16382,node16272x16382,node15888x16382,by simp⟩

theorem node10768x16382 : directEndpoint [5,5,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (1650 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59920x65530 : directEndpoint [5,5,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2992 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1],-4158),([5,3,2,2,1,1],-5346),([5,5,1,1,1,1],154),([5,5,2,2],1650)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14984x16382,node14992x16382,node15888x16382,node10768x16382,by simp⟩

theorem node256528x262122 : directEndpoint [5,5,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (3000 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1,1,1],5568),([5,3,2,2,1,1,1,1],4400),([5,5,1,1,1,1,1,1],-1176),([5,5,2,2,1,1],-2992)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64136x65530,node64144x65530,node65040x65530,node59920x65530,by simp⟩

theorem node14864x16382 : directEndpoint [5,5,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (1925 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43536x65530 : directEndpoint [5,5,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-550 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],-1650),([5,3,2,2,2],-1925),([5,5,2,1,1],1925),([5,5,2,2],1650)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x16382,node10896x16382,node14864x16382,node10768x16382,by simp⟩

theorem node174608x262122 : directEndpoint [5,5,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1848 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2],2530),([5,3,2,2,2,2],1936),([5,5,2,2,1,1],-2992),([5,5,2,2,2],-550)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43656x65530,node43664x65530,node59920x65530,node43536x65530,by simp⟩

theorem node961040x1048490 : directEndpoint [5,5,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (3020 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1,1],-8748),([5,3,2,2,2,2,1,1],-880),([5,5,2,2,1,1,1,1],3000),([5,5,2,2,2,2],1848)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240264x262122,node240272x262122,node256528x262122,node174608x262122,by simp⟩

theorem node16288x16382 : directEndpoint [6,2,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1155 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node15008x16382 : directEndpoint [6,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-945 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node64160x65530 : directEndpoint [6,2,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1650 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,1,1,1,1],-3750),([6,2,1,1,1,1,1,1],-1155),([6,2,2,2,1,1],-945)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16040x16382,node16288x16382,node15008x16382,by simp⟩

theorem node10912x16382 : directEndpoint [6,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-154 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43680x65530 : directEndpoint [6,2,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-672 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2],-1463),([6,2,2,2,1,1],-945),([6,2,2,2,2],-154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10920x16382,node15008x16382,node10912x16382,by simp⟩

theorem node240288x262122 : directEndpoint [6,2,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (7128 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1,1],4806),([6,2,2,2,1,1,1,1],-1650),([6,2,2,2,2,2],-672)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60072x65530,node64160x65530,node43680x65530,by simp⟩

theorem node15904x16382 : directEndpoint [6,4,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (945 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node65056x65530 : directEndpoint [6,4,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-3696 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1,1],-1596),([6,2,1,1,1,1,1,1],-1155),([6,4,1,1,1,1],945)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16264x16382,node16288x16382,node15904x16382,by simp⟩

theorem node10784x16382 : directEndpoint [6,4,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (4158 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node59936x65530 : directEndpoint [6,4,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-10206 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1],-4158),([6,2,2,2,1,1],-945),([6,4,1,1,1,1],945),([6,4,2,2],4158)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14984x16382,node15008x16382,node15904x16382,node10784x16382,by simp⟩

theorem node256544x262122 : directEndpoint [6,4,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (17820 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1,1,1],5568),([6,2,2,2,1,1,1,1],-1650),([6,4,1,1,1,1,1,1],-3696),([6,4,2,2,1,1],-10206)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64136x65530,node64160x65530,node65056x65530,node59936x65530,by simp⟩

theorem node14880x16382 : directEndpoint [6,4,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (5346 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node43552x65530 : directEndpoint [6,4,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2992 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],-1650),([6,2,2,2,2],-154),([6,4,2,1,1],5346),([6,4,2,2],4158)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x16382,node10912x16382,node14880x16382,node10784x16382,by simp⟩

theorem node174624x262122 : directEndpoint [6,4,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (9072 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2],2530),([6,2,2,2,2,2],-672),([6,4,2,2,1,1],-10206),([6,4,2,2,2],-2992)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43656x65530,node43680x65530,node59936x65530,node43552x65530,by simp⟩

theorem node961056x1048490 : directEndpoint [6,4,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-28512 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1,1],-8748),([6,2,2,2,2,2,1,1],7128),([6,4,2,2,1,1,1,1],17820),([6,4,2,2,2,2],9072)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240264x262122,node240288x262122,node256544x262122,node174624x262122,by simp⟩

theorem node63520x65530 : directEndpoint [6,6,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-672 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node260128x262122 : directEndpoint [6,6,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1848 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1,1],-1176),([6,4,1,1,1,1,1,1],-3696),([6,6,1,1,1,1],-672)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65040x65530,node65056x65530,node63520x65530,by simp⟩

theorem node43040x65530 : directEndpoint [6,6,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (2530 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239648x262122 : directEndpoint [6,6,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-9072 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,1,1],-2992),([6,4,2,2,1,1],-10206),([6,6,1,1,1,1],-672),([6,6,2,2],2530)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59920x65530,node59936x65530,node63520x65530,node43040x65530,by simp⟩

theorem node1026080x1048490 : directEndpoint [6,6,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (25740 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,1,1,1,1],3000),([6,4,2,2,1,1,1,1],17820),([6,6,1,1,1,1,1,1],-1848),([6,6,2,2,1,1],-9072)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node256528x262122,node256544x262122,node260128x262122,node239648x262122,by simp⟩

theorem node59424x65530 : directEndpoint [6,6,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1936 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node174112x262122 : directEndpoint [6,6,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1848 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],-550),([6,4,2,2,2],-2992),([6,6,2,1,1],1936),([6,6,2,2],2530)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x65530,node43552x65530,node59424x65530,node43040x65530,by simp⟩

theorem node698400x1048490 : directEndpoint [6,6,2,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (14448 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,2],1848),([6,4,2,2,2,2],9072),([6,6,2,2,1,1],-9072),([6,6,2,2,2],-1848)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174608x262122,node174624x262122,node239648x262122,node174112x262122,by simp⟩

theorem node3844128x4193962 : directEndpoint [6,6,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-71720 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,2,1,1],3020),([6,4,2,2,2,2,1,1],-28512),([6,6,2,2,1,1,1,1],25740),([6,6,2,2,2,2],14448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node961040x1048490,node961056x1048490,node1026080x1048490,node698400x1048490,by simp⟩

theorem node65152x65530 : directEndpoint [8,2,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2310 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node60032x65530 : directEndpoint [8,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-3696 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node256640x262122 : directEndpoint [8,2,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4356 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,1,1,1,1],-1650),([8,2,1,1,1,1,1,1],-2310),([8,2,2,2,1,1],-3696)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64160x65530,node65152x65530,node60032x65530,by simp⟩

theorem node43648x65530 : directEndpoint [8,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1176 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node174720x262122 : directEndpoint [8,2,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1848 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,2],-672),([8,2,2,2,1,1],-3696),([8,2,2,2,2],-1176)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43680x65530,node60032x65530,node43648x65530,by simp⟩

theorem node961152x1048490 : directEndpoint [8,2,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (924 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,2,1,1],7128),([8,2,2,2,1,1,1,1],4356),([8,2,2,2,2,2],1848)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240288x262122,node256640x262122,node174720x262122,by simp⟩

theorem node63616x65530 : directEndpoint [8,4,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1650 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node260224x262122 : directEndpoint [8,4,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-4356 : ℤ) := by
  refine certified_endpoint [([6,4,1,1,1,1,1,1],-3696),([8,2,1,1,1,1,1,1],-2310),([8,4,1,1,1,1],-1650)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65056x65530,node65152x65530,node63616x65530,by simp⟩

theorem node43136x65530 : directEndpoint [8,4,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (5568 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node239744x262122 : directEndpoint [8,4,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-17820 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,1,1],-10206),([8,2,2,2,1,1],-3696),([8,4,1,1,1,1],-1650),([8,4,2,2],5568)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59936x65530,node60032x65530,node63616x65530,node43136x65530,by simp⟩

theorem node1026176x1048490 : directEndpoint [8,4,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (44352 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,1,1,1,1],17820),([8,2,2,2,1,1,1,1],4356),([8,4,1,1,1,1,1,1],-4356),([8,4,2,2,1,1],-17820)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node256544x262122,node256640x262122,node260224x262122,node239744x262122,by simp⟩

theorem node59520x65530 : directEndpoint [8,4,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4400 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node174208x262122 : directEndpoint [8,4,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-3000 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2],-2992),([8,2,2,2,2],-1176),([8,4,2,1,1],4400),([8,4,2,2],5568)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43552x65530,node43648x65530,node59520x65530,node43136x65530,by simp⟩

theorem node698496x1048490 : directEndpoint [8,4,2,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (25740 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2,2],9072),([8,2,2,2,2,2],1848),([8,4,2,2,1,1],-17820),([8,4,2,2,2],-3000)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174624x262122,node174720x262122,node239744x262122,node174208x262122,by simp⟩

theorem node3844224x4193962 : directEndpoint [8,4,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-97680 : ℤ) := by
  refine certified_endpoint [([6,4,2,2,2,2,1,1],-28512),([8,2,2,2,2,2,1,1],924),([8,4,2,2,1,1,1,1],44352),([8,4,2,2,2,2],25740)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node961056x1048490,node961152x1048490,node1026176x1048490,node698496x1048490,by simp⟩

theorem node57472x65530 : directEndpoint [8,6,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4806 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node254080x262122 : directEndpoint [8,6,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-7128 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1,1],-672),([8,4,1,1,1,1],-1650),([8,6,1,1],4806)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63520x65530,node63616x65530,node57472x65530,by simp⟩

theorem node1040512x1048490 : directEndpoint [8,6,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (924 : ℤ) := by
  refine certified_endpoint [([6,6,1,1,1,1,1,1],-1848),([8,4,1,1,1,1,1,1],-4356),([8,6,1,1,1,1],-7128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node260128x262122,node260224x262122,node254080x262122,by simp⟩

theorem node41088x65530 : directEndpoint [8,6,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (5456 : ℤ) := by
  rw [←scan_endpoint_eq]
  decide +kernel

theorem node172160x262122 : directEndpoint [8,6,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (8748 : ℤ) := by
  refine certified_endpoint [([6,6,2,2],2530),([8,4,2,2],5568),([8,6,1,1],4806),([8,6,2],5456)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43040x65530,node43136x65530,node57472x65530,node41088x65530,by simp⟩

theorem node958592x1048490 : directEndpoint [8,6,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-28512 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,1,1],-9072),([8,4,2,2,1,1],-17820),([8,6,1,1,1,1],-7128),([8,6,2,2],8748)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239648x262122,node239744x262122,node254080x262122,node172160x262122,by simp⟩

theorem node4104320x4193962 : directEndpoint [8,6,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (97680 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,1,1,1,1],25740),([8,4,2,2,1,1,1,1],44352),([8,6,1,1,1,1,1,1],924),([8,6,2,2,1,1],-28512)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1026080x1048490,node1026176x1048490,node1040512x1048490,node958592x1048490,by simp⟩

theorem node237696x262122 : directEndpoint [8,6,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (880 : ℤ) := by
  refine certified_endpoint [([6,6,2,1,1],1936),([8,4,2,1,1],4400),([8,6,2],5456)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59424x65530,node59520x65530,node41088x65530,by simp⟩

theorem node696448x1048490 : directEndpoint [8,6,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (3020 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2],-1848),([8,4,2,2,2],-3000),([8,6,2,1,1],880),([8,6,2,2],8748)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node174112x262122,node174208x262122,node237696x262122,node172160x262122,by simp⟩

theorem node2793600x4193962 : directEndpoint [8,6,2,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (71720 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2,2],14448),([8,4,2,2,2,2],25740),([8,6,2,2,1,1],-28512),([8,6,2,2,2],3020)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node698400x1048490,node698496x1048490,node958592x1048490,node696448x1048490,by simp⟩

theorem node15376512x16775850 : directEndpoint [8,6,2,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-338800 : ℤ) := by
  refine certified_endpoint [([6,6,2,2,2,2,1,1],-71720),([8,4,2,2,2,2,1,1],-97680),([8,6,2,2,1,1,1,1],97680),([8,6,2,2,2,2],71720)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3844128x4193962,node3844224x4193962,node4104320x4193962,node2793600x4193962,by simp⟩

theorem node122822784x134206804 : directEndpoint [8,6,4,3,2,2,1,1] [3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (338800 : ℤ) := by
  refine certified_endpoint [([8,6,2,2,2,2,1,1],-338800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15376512x16775850,by simp⟩

theorem pass134206804 : sourceCheck [3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,scan_source_eq,sourceHint,source,node122822784x134206804]
  decide +kernel

#print axioms pass134206804
end
end KiwiLean.S0047.FiniteAtlas27
