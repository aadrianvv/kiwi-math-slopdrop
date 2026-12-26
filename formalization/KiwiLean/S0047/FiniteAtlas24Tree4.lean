import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas24Data
import KiwiLean.S0047.FiniteAtlas24Tree3

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas24
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node7508x8186 : directEndpoint [3,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (268 : ℤ) := by
  decide +kernel

theorem node2004x2046 : directEndpoint [3,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1] = (-190 : ℤ) := by
  decide +kernel

theorem node2020x2046 : directEndpoint [3,3,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1] = (-119 : ℤ) := by
  decide +kernel

theorem node1828x2046 : directEndpoint [3,3,3,1,1] [2,1,1,1,1,1,1,1,1,1] = (-84 : ℤ) := by
  decide +kernel

theorem node7972x8186 : directEndpoint [3,3,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (155 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],-190),([3,3,1,1,1,1,1],-119),([3,3,3,1,1],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x2046,node2020x2046,node1828x2046,by simp⟩

theorem node5412x8186 : directEndpoint [3,3,3,2,2] [2,2,1,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem node29988x32746 : directEndpoint [3,3,3,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-543 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,1,1],268),([3,3,3,1,1,1,1],155),([3,3,3,2,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7508x8186,node7972x8186,node5412x8186,by simp⟩

theorem node2024x2046 : directEndpoint [4,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1] = (-162 : ℤ) := by
  decide +kernel

theorem node1928x2046 : directEndpoint [4,4,1,1,1] [2,1,1,1,1,1,1,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node8072x8186 : directEndpoint [4,4,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],-119),([4,2,1,1,1,1,1],-162),([4,4,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x2046,node2024x2046,node1928x2046,by simp⟩

theorem node7304x8186 : directEndpoint [4,4,3,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (27 : ℤ) := by
  decide +kernel

theorem node31880x32746 : directEndpoint [4,4,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],155),([4,4,1,1,1,1,1],-28),([4,4,3,1,1],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x8186,node8072x8186,node7304x8186,by simp⟩

theorem node5256x8186 : directEndpoint [4,4,3,2] [2,2,1,1,1,1,1,1,1,1,1] = (84 : ℤ) := by
  decide +kernel

theorem node21640x32746 : directEndpoint [4,4,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (-63 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],120),([4,4,3,1,1],27),([4,4,3,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x8186,node7304x8186,node5256x8186,by simp⟩

theorem node119944x130986 : directEndpoint [4,4,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (816 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,1,1],-543),([4,4,3,1,1,1,1],-210),([4,4,3,2,2],-63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29988x32746,node31880x32746,node21640x32746,by simp⟩

theorem node2032x2046 : directEndpoint [5,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  decide +kernel

theorem node1872x2046 : directEndpoint [5,2,2,1,1] [2,1,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  decide +kernel

theorem node8016x8186 : directEndpoint [5,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],-190),([5,1,1,1,1,1,1],-42),([5,2,2,1,1],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x2046,node2032x2046,node1872x2046,by simp⟩

theorem node5456x8186 : directEndpoint [5,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem node30032x32746 : directEndpoint [5,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (423 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,1,1],268),([5,2,2,1,1,1,1],-120),([5,2,2,2,2],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7508x8186,node8016x8186,node5456x8186,by simp⟩

theorem node1936x2046 : directEndpoint [5,3,1,1,1] [2,1,1,1,1,1,1,1,1,1] = (28 : ℤ) := by
  decide +kernel

theorem node8080x8186 : directEndpoint [5,3,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-189 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],-119),([5,1,1,1,1,1,1],-42),([5,3,1,1,1],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x2046,node2032x2046,node1936x2046,by simp⟩

theorem node7312x8186 : directEndpoint [5,3,3,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  decide +kernel

theorem node31888x32746 : directEndpoint [5,3,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (198 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],155),([5,2,2,1,1,1,1],-120),([5,3,1,1,1,1,1],-189),([5,3,3,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x8186,node8016x8186,node8080x8186,node7312x8186,by simp⟩

theorem node5264x8186 : directEndpoint [5,3,3,2] [2,2,1,1,1,1,1,1,1,1,1] = (27 : ℤ) := by
  decide +kernel

theorem node21648x32746 : directEndpoint [5,3,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (294 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],120),([5,2,2,2,2],-35),([5,3,3,1,1],-112),([5,3,3,2],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x8186,node5456x8186,node7312x8186,node5264x8186,by simp⟩

theorem node119952x130986 : directEndpoint [5,3,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-1458 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,1,1],-543),([5,2,2,2,2,1,1],423),([5,3,3,1,1,1,1],198),([5,3,3,2,2],294)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29988x32746,node30032x32746,node31888x32746,node21648x32746,by simp⟩

theorem node7696x8186 : directEndpoint [5,5,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem node32272x32746 : directEndpoint [5,5,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-126 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1],-28),([5,3,1,1,1,1,1],-189),([5,5,1,1,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8072x8186,node8080x8186,node7696x8186,by simp⟩

theorem node4624x8186 : directEndpoint [5,5,3] [2,2,1,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem node29200x32746 : directEndpoint [5,5,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-294 : ℤ) := by
  refine certified_endpoint [([4,4,3,1,1],27),([5,3,3,1,1],-112),([5,5,1,1,1],-35),([5,5,3],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7304x8186,node7312x8186,node7696x8186,node4624x8186,by simp⟩

theorem node127504x130986 : directEndpoint [5,5,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (576 : ℤ) := by
  refine certified_endpoint [([4,4,3,1,1,1,1],-210),([5,3,3,1,1,1,1],198),([5,5,1,1,1,1,1],-126),([5,5,3,1,1],-294)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31880x32746,node31888x32746,node32272x32746,node29200x32746,by simp⟩

theorem node21008x32746 : directEndpoint [5,5,3,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (63 : ℤ) := by
  decide +kernel

theorem node86544x130986 : directEndpoint [5,5,3,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (714 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,2],-63),([5,3,3,2,2],294),([5,5,3,1,1],-294),([5,5,3,2],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21640x32746,node21648x32746,node29200x32746,node21008x32746,by simp⟩

theorem node479760x523946 : directEndpoint [5,5,3,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-3564 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,2,1,1],816),([5,3,3,2,2,1,1],-1458),([5,5,3,1,1,1,1],576),([5,5,3,2,2],714)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node119944x130986,node119952x130986,node127504x130986,node86544x130986,by simp⟩

theorem node8128x8186 : directEndpoint [7,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-84 : ℤ) := by
  decide +kernel

theorem node7488x8186 : directEndpoint [7,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-189 : ℤ) := by
  decide +kernel

theorem node32064x32746 : directEndpoint [7,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (153 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1],-120),([7,1,1,1,1,1,1],-84),([7,2,2,1,1],-189)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8016x8186,node8128x8186,node7488x8186,by simp⟩

theorem node5440x8186 : directEndpoint [7,2,2,2] [2,2,1,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  decide +kernel

theorem node21824x32746 : directEndpoint [7,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],-35),([7,2,2,1,1],-189),([7,2,2,2],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8186,node7488x8186,node5440x8186,by simp⟩

theorem node120128x130986 : directEndpoint [7,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1],423),([7,2,2,1,1,1,1],153),([7,2,2,2,2],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30032x32746,node32064x32746,node21824x32746,by simp⟩

theorem node7744x8186 : directEndpoint [7,3,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-120 : ℤ) := by
  decide +kernel

theorem node32320x32746 : directEndpoint [7,3,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-153 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1],-189),([7,1,1,1,1,1,1],-84),([7,3,1,1,1],-120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8080x8186,node8128x8186,node7744x8186,by simp⟩

theorem node4672x8186 : directEndpoint [7,3,3] [2,2,1,1,1,1,1,1,1,1,1] = (155 : ℤ) := by
  decide +kernel

theorem node29248x32746 : directEndpoint [7,3,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-198 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],-112),([7,2,2,1,1],-189),([7,3,1,1,1],-120),([7,3,3],155)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8186,node7488x8186,node7744x8186,node4672x8186,by simp⟩

theorem node127552x130986 : directEndpoint [7,3,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],198),([7,2,2,1,1,1,1],153),([7,3,1,1,1,1,1],-153),([7,3,3,1,1],-198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x32746,node32064x32746,node32320x32746,node29248x32746,by simp⟩

theorem node21056x32746 : directEndpoint [7,3,3,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([5,3,3,2],27),([7,2,2,2],-28),([7,3,3],155)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5264x8186,node5440x8186,node4672x8186,by simp⟩

theorem node86592x130986 : directEndpoint [7,3,3,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (576 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],294),([7,2,2,2,2],126),([7,3,3,1,1],-198),([7,3,3,2],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x32746,node21824x32746,node29248x32746,node21056x32746,by simp⟩

theorem node479808x523946 : directEndpoint [7,3,3,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-2268 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,1,1],-1458),([7,2,2,2,2,1,1],144),([7,3,3,1,1,1,1],90),([7,3,3,2,2],576)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node119952x130986,node120128x130986,node127552x130986,node86592x130986,by simp⟩

theorem node6208x8186 : directEndpoint [7,5,1] [2,2,1,1,1,1,1,1,1,1,1] = (268 : ℤ) := by
  decide +kernel

theorem node30784x32746 : directEndpoint [7,5,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-423 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1],-35),([7,3,1,1,1],-120),([7,5,1],268)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7696x8186,node7744x8186,node6208x8186,by simp⟩

theorem node129088x130986 : directEndpoint [7,5,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1],-126),([7,3,1,1,1,1,1],-153),([7,5,1,1,1],-423)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32272x32746,node32320x32746,node30784x32746,by simp⟩

theorem node18496x32746 : directEndpoint [7,5,3] [2,2,2,1,1,1,1,1,1,1,1,1] = (543 : ℤ) := by
  decide +kernel

theorem node116800x130986 : directEndpoint [7,5,3,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-1458 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1],-294),([7,3,3,1,1],-198),([7,5,1,1,1],-423),([7,5,3],543)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29200x32746,node29248x32746,node30784x32746,node18496x32746,by simp⟩

theorem node510016x523946 : directEndpoint [7,5,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (2268 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1,1,1],576),([7,3,3,1,1,1,1],90),([7,5,1,1,1,1,1],144),([7,5,3,1,1],-1458)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127504x130986,node127552x130986,node129088x130986,node116800x130986,by simp⟩

theorem node84032x130986 : directEndpoint [7,5,3,2] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (816 : ℤ) := by
  refine certified_endpoint [([5,5,3,2],63),([7,3,3,2],210),([7,5,3],543)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21008x32746,node21056x32746,node18496x32746,by simp⟩

theorem node346176x523946 : directEndpoint [7,5,3,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (3564 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2],714),([7,3,3,2,2],576),([7,5,3,1,1],-1458),([7,5,3,2],816)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86544x130986,node86592x130986,node116800x130986,node84032x130986,by simp⟩

theorem node1919040x2095786 : directEndpoint [7,5,3,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-11664 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,1,1],-3564),([7,3,3,2,2,1,1],-2268),([7,5,3,1,1,1,1],2268),([7,5,3,2,2],3564)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479760x523946,node479808x523946,node510016x523946,node346176x523946,by simp⟩

theorem node15239232x16766292 : directEndpoint [7,5,4,4,2,1,1] [3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (11664 : ℤ) := by
  refine certified_endpoint [([7,5,3,2,2,1,1],-11664)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919040x2095786,by simp⟩

theorem pass16766292 : sourceCheck [3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node15239232x16766292]
  decide +kernel

theorem node7508x8106 : directEndpoint [3,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1] = (12 : ℤ) := by
  decide +kernel

theorem node2004x2026 : directEndpoint [3,2,2,1,1,1,1] [2,2,2,1,1,1,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem node2020x2026 : directEndpoint [3,3,1,1,1,1,1] [2,2,2,1,1,1,1,1] = (-3 : ℤ) := by
  decide +kernel

theorem node1828x2026 : directEndpoint [3,3,3,1,1] [2,2,2,1,1,1,1,1] = (-8 : ℤ) := by
  decide +kernel

theorem node7972x8106 : directEndpoint [3,3,3,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],-10),([3,3,1,1,1,1,1],-3),([3,3,3,1,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x2026,node2020x2026,node1828x2026,by simp⟩

theorem node5412x8106 : directEndpoint [3,3,3,2,2] [2,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem node29988x32426 : directEndpoint [3,3,3,2,2,1,1] [2,2,2,2,2,1,1,1,1,1] = (-35 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,1,1],12),([3,3,3,1,1,1,1],15),([3,3,3,2,2],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7508x8106,node7972x8106,node5412x8106,by simp⟩

theorem node2024x2026 : directEndpoint [4,2,1,1,1,1,1] [2,2,2,1,1,1,1,1] = (18 : ℤ) := by
  decide +kernel

theorem node1928x2026 : directEndpoint [4,4,1,1,1] [2,2,2,1,1,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node8072x8106 : directEndpoint [4,4,1,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],-3),([4,2,1,1,1,1,1],18),([4,4,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x2026,node2024x2026,node1928x2026,by simp⟩

theorem node7304x8106 : directEndpoint [4,4,3,1,1] [2,2,2,2,1,1,1,1,1] = (-9 : ℤ) := by
  decide +kernel

theorem node31880x32426 : directEndpoint [4,4,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],15),([4,4,1,1,1,1,1],36),([4,4,3,1,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x8106,node8072x8106,node7304x8106,by simp⟩

theorem node5256x8106 : directEndpoint [4,4,3,2] [2,2,2,2,1,1,1,1,1] = (4 : ℤ) := by
  decide +kernel

theorem node21640x32426 : directEndpoint [4,4,3,2,2] [2,2,2,2,2,1,1,1,1,1] = (5 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],8),([4,4,3,1,1],-9),([4,4,3,2],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x8106,node7304x8106,node5256x8106,by simp⟩

theorem node119944x129706 : directEndpoint [4,4,3,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,1,1],-35),([4,4,3,1,1,1,1],30),([4,4,3,2,2],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29988x32426,node31880x32426,node21640x32426,by simp⟩

theorem node2032x2026 : directEndpoint [5,1,1,1,1,1,1] [2,2,2,1,1,1,1,1] = (14 : ℤ) := by
  decide +kernel

theorem node1872x2026 : directEndpoint [5,2,2,1,1] [2,2,2,1,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem node8016x8106 : directEndpoint [5,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],-10),([5,1,1,1,1,1,1],14),([5,2,2,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x2026,node2032x2026,node1872x2026,by simp⟩

theorem node5456x8106 : directEndpoint [5,2,2,2,2] [2,2,2,2,1,1,1,1,1] = (-3 : ℤ) := by
  decide +kernel

theorem node30032x32426 : directEndpoint [5,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1] = (55 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,1,1],12),([5,2,2,1,1,1,1],-40),([5,2,2,2,2],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7508x8106,node8016x8106,node5456x8106,by simp⟩

theorem node1936x2026 : directEndpoint [5,3,1,1,1] [2,2,2,1,1,1,1,1] = (-16 : ℤ) := by
  decide +kernel

theorem node8080x8106 : directEndpoint [5,3,1,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (27 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],-3),([5,1,1,1,1,1,1],14),([5,3,1,1,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x2026,node2032x2026,node1936x2026,by simp⟩

theorem node7312x8106 : directEndpoint [5,3,3,1,1] [2,2,2,2,1,1,1,1,1] = (-48 : ℤ) := by
  decide +kernel

theorem node31888x32426 : directEndpoint [5,3,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (130 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],15),([5,2,2,1,1,1,1],-40),([5,3,1,1,1,1,1],27),([5,3,3,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x8106,node8016x8106,node8080x8106,node7312x8106,by simp⟩

theorem node5264x8106 : directEndpoint [5,3,3,2] [2,2,2,2,1,1,1,1,1] = (-9 : ℤ) := by
  decide +kernel

theorem node21648x32426 : directEndpoint [5,3,3,2,2] [2,2,2,2,2,1,1,1,1,1] = (50 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],8),([5,2,2,2,2],-3),([5,3,3,1,1],-48),([5,3,3,2],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x8106,node5456x8106,node7312x8106,node5264x8106,by simp⟩

theorem node119952x129706 : directEndpoint [5,3,3,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-270 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,1,1],-35),([5,2,2,2,2,1,1],55),([5,3,3,1,1,1,1],130),([5,3,3,2,2],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29988x32426,node30032x32426,node31888x32426,node21648x32426,by simp⟩

theorem node7696x8106 : directEndpoint [5,5,1,1,1] [2,2,2,2,1,1,1,1,1] = (-3 : ℤ) := by
  decide +kernel

theorem node32272x32426 : directEndpoint [5,5,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1],36),([5,3,1,1,1,1,1],27),([5,5,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8072x8106,node8080x8106,node7696x8106,by simp⟩

theorem node4624x8106 : directEndpoint [5,5,3] [2,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem node29200x32426 : directEndpoint [5,5,3,1,1] [2,2,2,2,2,1,1,1,1,1] = (-50 : ℤ) := by
  refine certified_endpoint [([4,4,3,1,1],-9),([5,3,3,1,1],-48),([5,5,1,1,1],-3),([5,5,3],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7304x8106,node7312x8106,node7696x8106,node4624x8106,by simp⟩

theorem node127504x129706 : directEndpoint [5,5,3,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([4,4,3,1,1,1,1],30),([5,3,3,1,1,1,1],130),([5,5,1,1,1,1,1],-6),([5,5,3,1,1],-50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31880x32426,node31888x32426,node32272x32426,node29200x32426,by simp⟩

theorem node21008x32426 : directEndpoint [5,5,3,2] [2,2,2,2,2,1,1,1,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem node86544x129706 : directEndpoint [5,5,3,2,2] [2,2,2,2,2,2,1,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,2],5),([5,3,3,2,2],50),([5,5,3,1,1],-50),([5,5,3,2],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21640x32426,node21648x32426,node29200x32426,node21008x32426,by simp⟩

theorem node479760x518826 : directEndpoint [5,5,3,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-504 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,2,1,1],0),([5,3,3,2,2,1,1],-270),([5,5,3,1,1,1,1],144),([5,5,3,2,2],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node119944x129706,node119952x129706,node127504x129706,node86544x129706,by simp⟩

theorem node8128x8106 : directEndpoint [7,1,1,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (28 : ℤ) := by
  decide +kernel

theorem node7488x8106 : directEndpoint [7,2,2,1,1] [2,2,2,2,1,1,1,1,1] = (27 : ℤ) := by
  decide +kernel

theorem node32064x32426 : directEndpoint [7,2,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-95 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1],-40),([7,1,1,1,1,1,1],28),([7,2,2,1,1],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8016x8106,node8128x8106,node7488x8106,by simp⟩

theorem node5440x8106 : directEndpoint [7,2,2,2] [2,2,2,2,1,1,1,1,1] = (36 : ℤ) := by
  decide +kernel

theorem node21824x32426 : directEndpoint [7,2,2,2,2] [2,2,2,2,2,1,1,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],-3),([7,2,2,1,1],27),([7,2,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8106,node7488x8106,node5440x8106,by simp⟩

theorem node120128x129706 : directEndpoint [7,2,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1],55),([7,2,2,1,1,1,1],-95),([7,2,2,2,2],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30032x32426,node32064x32426,node21824x32426,by simp⟩

theorem node7744x8106 : directEndpoint [7,3,1,1,1] [2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  decide +kernel

theorem node32320x32426 : directEndpoint [7,3,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (95 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1],27),([7,1,1,1,1,1,1],28),([7,3,1,1,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8080x8106,node8128x8106,node7744x8106,by simp⟩

theorem node4672x8106 : directEndpoint [7,3,3] [2,2,2,2,1,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node29248x32426 : directEndpoint [7,3,3,1,1] [2,2,2,2,2,1,1,1,1,1] = (-130 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],-48),([7,2,2,1,1],27),([7,3,1,1,1],-40),([7,3,3],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8106,node7488x8106,node7744x8106,node4672x8106,by simp⟩

theorem node127552x129706 : directEndpoint [7,3,3,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (450 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],130),([7,2,2,1,1,1,1],-95),([7,3,1,1,1,1,1],95),([7,3,3,1,1],-130)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x32426,node32064x32426,node32320x32426,node29248x32426,by simp⟩

theorem node21056x32426 : directEndpoint [7,3,3,2] [2,2,2,2,2,1,1,1,1,1] = (-30 : ℤ) := by
  refine certified_endpoint [([5,3,3,2],-9),([7,2,2,2],36),([7,3,3],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5264x8106,node5440x8106,node4672x8106,by simp⟩

theorem node86592x129706 : directEndpoint [7,3,3,2,2] [2,2,2,2,2,2,1,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],50),([7,2,2,2,2],6),([7,3,3,1,1],-130),([7,3,3,2],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x32426,node21824x32426,node29248x32426,node21056x32426,by simp⟩

theorem node479808x518826 : directEndpoint [7,3,3,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-1008 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,1,1],-270),([7,2,2,2,2,1,1],144),([7,3,3,1,1,1,1],450),([7,3,3,2,2],144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node119952x129706,node120128x129706,node127552x129706,node86592x129706,by simp⟩

theorem node6208x8106 : directEndpoint [7,5,1] [2,2,2,2,1,1,1,1,1] = (12 : ℤ) := by
  decide +kernel

theorem node30784x32426 : directEndpoint [7,5,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-55 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1],-3),([7,3,1,1,1],-40),([7,5,1],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7696x8106,node7744x8106,node6208x8106,by simp⟩

theorem node129088x129706 : directEndpoint [7,5,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1],-6),([7,3,1,1,1,1,1],95),([7,5,1,1,1],-55)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32272x32426,node32320x32426,node30784x32426,by simp⟩

theorem node18496x32426 : directEndpoint [7,5,3] [2,2,2,2,2,1,1,1,1,1] = (35 : ℤ) := by
  decide +kernel

theorem node116800x129706 : directEndpoint [7,5,3,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-270 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1],-50),([7,3,3,1,1],-130),([7,5,1,1,1],-55),([7,5,3],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29200x32426,node29248x32426,node30784x32426,node18496x32426,by simp⟩

theorem node510016x518826 : directEndpoint [7,5,3,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (1008 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1,1,1],144),([7,3,3,1,1,1,1],450),([7,5,1,1,1,1,1],144),([7,5,3,1,1],-270)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127504x129706,node127552x129706,node129088x129706,node116800x129706,by simp⟩

theorem node84032x129706 : directEndpoint [7,5,3,2] [2,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,2],-5),([7,3,3,2],-30),([7,5,3],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21008x32426,node21056x32426,node18496x32426,by simp⟩

theorem node346176x518826 : directEndpoint [7,5,3,2,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (504 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2],90),([7,3,3,2,2],144),([7,5,3,1,1],-270),([7,5,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86544x129706,node86592x129706,node116800x129706,node84032x129706,by simp⟩

theorem node1919040x2075306 : directEndpoint [7,5,3,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-3024 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,1,1],-504),([7,3,3,2,2,1,1],-1008),([7,5,3,1,1,1,1],1008),([7,5,3,2,2],504)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479760x518826,node479808x518826,node510016x518826,node346176x518826,by simp⟩

theorem node15239232x16602452 : directEndpoint [7,5,4,4,2,1,1] [3,2,2,2,2,2,2,2,2,1,1,1,1,1] = (3024 : ℤ) := by
  refine certified_endpoint [([7,5,3,2,2,1,1],-3024)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919040x2075306,by simp⟩

theorem pass16602452 : sourceCheck [3,2,2,2,2,2,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node15239232x16602452]
  decide +kernel

theorem node7508x6826 : directEndpoint [3,2,2,2,2,1,1] [2,2,2,2,2,2,1] = (-20 : ℤ) := by
  decide +kernel

theorem node2004x1706 : directEndpoint [3,2,2,1,1,1,1] [2,2,2,2,2,1] = (10 : ℤ) := by
  decide +kernel

theorem node2020x1706 : directEndpoint [3,3,1,1,1,1,1] [2,2,2,2,2,1] = (-15 : ℤ) := by
  decide +kernel

theorem node1828x1706 : directEndpoint [3,3,3,1,1] [2,2,2,2,2,1] = (20 : ℤ) := by
  decide +kernel

theorem node7972x6826 : directEndpoint [3,3,3,1,1,1,1] [2,2,2,2,2,2,1] = (-45 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],10),([3,3,1,1,1,1,1],-15),([3,3,3,1,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x1706,node2020x1706,node1828x1706,by simp⟩

theorem node5412x6826 : directEndpoint [3,3,3,2,2] [2,2,2,2,2,2,1] = (-40 : ℤ) := by
  decide +kernel

theorem node29988x27306 : directEndpoint [3,3,3,2,2,1,1] [2,2,2,2,2,2,2,1] = (105 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,1,1],-20),([3,3,3,1,1,1,1],-45),([3,3,3,2,2],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7508x6826,node7972x6826,node5412x6826,by simp⟩

theorem node2024x1706 : directEndpoint [4,2,1,1,1,1,1] [2,2,2,2,2,1] = (6 : ℤ) := by
  decide +kernel

theorem node1928x1706 : directEndpoint [4,4,1,1,1] [2,2,2,2,2,1] = (-15 : ℤ) := by
  decide +kernel

theorem node8072x6826 : directEndpoint [4,4,1,1,1,1,1] [2,2,2,2,2,2,1] = (36 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],-15),([4,2,1,1,1,1,1],6),([4,4,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x1706,node2024x1706,node1928x1706,by simp⟩

theorem node7304x6826 : directEndpoint [4,4,3,1,1] [2,2,2,2,2,2,1] = (-45 : ℤ) := by
  decide +kernel

theorem node31880x27306 : directEndpoint [4,4,3,1,1,1,1] [2,2,2,2,2,2,2,1] = (126 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],-45),([4,4,1,1,1,1,1],36),([4,4,3,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x6826,node8072x6826,node7304x6826,by simp⟩

theorem node5256x6826 : directEndpoint [4,4,3,2] [2,2,2,2,2,2,1] = (20 : ℤ) := by
  decide +kernel

theorem node21640x27306 : directEndpoint [4,4,3,2,2] [2,2,2,2,2,2,2,1] = (105 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],-40),([4,4,3,1,1],-45),([4,4,3,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x6826,node7304x6826,node5256x6826,by simp⟩

theorem node119944x109226 : directEndpoint [4,4,3,2,2,1,1] [2,2,2,2,2,2,2,2,1] = (-336 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,1,1],105),([4,4,3,1,1,1,1],126),([4,4,3,2,2],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29988x27306,node31880x27306,node21640x27306,by simp⟩

theorem node2032x1706 : directEndpoint [5,1,1,1,1,1,1] [2,2,2,2,2,1] = (-10 : ℤ) := by
  decide +kernel

theorem node1872x1706 : directEndpoint [5,2,2,1,1] [2,2,2,2,2,1] = (-20 : ℤ) := by
  decide +kernel

theorem node8016x6826 : directEndpoint [5,2,2,1,1,1,1] [2,2,2,2,2,2,1] = (40 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],10),([5,1,1,1,1,1,1],-10),([5,2,2,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x1706,node2032x1706,node1872x1706,by simp⟩

theorem node5456x6826 : directEndpoint [5,2,2,2,2] [2,2,2,2,2,2,1] = (45 : ℤ) := by
  decide +kernel

theorem node30032x27306 : directEndpoint [5,2,2,2,2,1,1] [2,2,2,2,2,2,2,1] = (-105 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,1,1],-20),([5,2,2,1,1,1,1],40),([5,2,2,2,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7508x6826,node8016x6826,node5456x6826,by simp⟩

theorem node1936x1706 : directEndpoint [5,3,1,1,1] [2,2,2,2,2,1] = (20 : ℤ) := by
  decide +kernel

theorem node8080x6826 : directEndpoint [5,3,1,1,1,1,1] [2,2,2,2,2,2,1] = (-45 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],-15),([5,1,1,1,1,1,1],-10),([5,3,1,1,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x1706,node2032x1706,node1936x1706,by simp⟩

theorem node7312x6826 : directEndpoint [5,3,3,1,1] [2,2,2,2,2,2,1] = (80 : ℤ) := by
  decide +kernel

theorem node31888x27306 : directEndpoint [5,3,3,1,1,1,1] [2,2,2,2,2,2,2,1] = (-210 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],-45),([5,2,2,1,1,1,1],40),([5,3,1,1,1,1,1],-45),([5,3,3,1,1],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x6826,node8016x6826,node8080x6826,node7312x6826,by simp⟩

theorem node5264x6826 : directEndpoint [5,3,3,2] [2,2,2,2,2,2,1] = (-45 : ℤ) := by
  decide +kernel

theorem node21648x27306 : directEndpoint [5,3,3,2,2] [2,2,2,2,2,2,2,1] = (-210 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],-40),([5,2,2,2,2],45),([5,3,3,1,1],80),([5,3,3,2],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x6826,node5456x6826,node7312x6826,node5264x6826,by simp⟩

theorem node119952x109226 : directEndpoint [5,3,3,2,2,1,1] [2,2,2,2,2,2,2,2,1] = (630 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,1,1],105),([5,2,2,2,2,1,1],-105),([5,3,3,1,1,1,1],-210),([5,3,3,2,2],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29988x27306,node30032x27306,node31888x27306,node21648x27306,by simp⟩

theorem node7696x6826 : directEndpoint [5,5,1,1,1] [2,2,2,2,2,2,1] = (45 : ℤ) := by
  decide +kernel

theorem node32272x27306 : directEndpoint [5,5,1,1,1,1,1] [2,2,2,2,2,2,2,1] = (-126 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1],36),([5,3,1,1,1,1,1],-45),([5,5,1,1,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8072x6826,node8080x6826,node7696x6826,by simp⟩

theorem node4624x6826 : directEndpoint [5,5,3] [2,2,2,2,2,2,1] = (-40 : ℤ) := by
  decide +kernel

theorem node29200x27306 : directEndpoint [5,5,3,1,1] [2,2,2,2,2,2,2,1] = (210 : ℤ) := by
  refine certified_endpoint [([4,4,3,1,1],-45),([5,3,3,1,1],80),([5,5,1,1,1],45),([5,5,3],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7304x6826,node7312x6826,node7696x6826,node4624x6826,by simp⟩

theorem node127504x109226 : directEndpoint [5,5,3,1,1,1,1] [2,2,2,2,2,2,2,2,1] = (-672 : ℤ) := by
  refine certified_endpoint [([4,4,3,1,1,1,1],126),([5,3,3,1,1,1,1],-210),([5,5,1,1,1,1,1],-126),([5,5,3,1,1],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31880x27306,node31888x27306,node32272x27306,node29200x27306,by simp⟩

theorem node21008x27306 : directEndpoint [5,5,3,2] [2,2,2,2,2,2,2,1] = (-105 : ℤ) := by
  decide +kernel

theorem node86544x109226 : directEndpoint [5,5,3,2,2] [2,2,2,2,2,2,2,2,1] = (-630 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,2],105),([5,3,3,2,2],-210),([5,5,3,1,1],210),([5,5,3,2],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21640x27306,node21648x27306,node29200x27306,node21008x27306,by simp⟩

theorem node479760x436906 : directEndpoint [5,5,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,1] = (2268 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,2,1,1],-336),([5,3,3,2,2,1,1],630),([5,5,3,1,1,1,1],-672),([5,5,3,2,2],-630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node119944x109226,node119952x109226,node127504x109226,node86544x109226,by simp⟩

theorem node8128x6826 : directEndpoint [7,1,1,1,1,1,1] [2,2,2,2,2,2,1] = (-20 : ℤ) := by
  decide +kernel

theorem node7488x6826 : directEndpoint [7,2,2,1,1] [2,2,2,2,2,2,1] = (-45 : ℤ) := by
  decide +kernel

theorem node32064x27306 : directEndpoint [7,2,2,1,1,1,1] [2,2,2,2,2,2,2,1] = (105 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1],40),([7,1,1,1,1,1,1],-20),([7,2,2,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8016x6826,node8128x6826,node7488x6826,by simp⟩

theorem node5440x6826 : directEndpoint [7,2,2,2] [2,2,2,2,2,2,1] = (36 : ℤ) := by
  decide +kernel

theorem node21824x27306 : directEndpoint [7,2,2,2,2] [2,2,2,2,2,2,2,1] = (126 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],45),([7,2,2,1,1],-45),([7,2,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x6826,node7488x6826,node5440x6826,by simp⟩

theorem node120128x109226 : directEndpoint [7,2,2,2,2,1,1] [2,2,2,2,2,2,2,2,1] = (-336 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1],-105),([7,2,2,1,1,1,1],105),([7,2,2,2,2],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30032x27306,node32064x27306,node21824x27306,by simp⟩

theorem node7744x6826 : directEndpoint [7,3,1,1,1] [2,2,2,2,2,2,1] = (40 : ℤ) := by
  decide +kernel

theorem node32320x27306 : directEndpoint [7,3,1,1,1,1,1] [2,2,2,2,2,2,2,1] = (-105 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1],-45),([7,1,1,1,1,1,1],-20),([7,3,1,1,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8080x6826,node8128x6826,node7744x6826,by simp⟩

theorem node4672x6826 : directEndpoint [7,3,3] [2,2,2,2,2,2,1] = (-45 : ℤ) := by
  decide +kernel

theorem node29248x27306 : directEndpoint [7,3,3,1,1] [2,2,2,2,2,2,2,1] = (210 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],80),([7,2,2,1,1],-45),([7,3,1,1,1],40),([7,3,3],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x6826,node7488x6826,node7744x6826,node4672x6826,by simp⟩

theorem node127552x109226 : directEndpoint [7,3,3,1,1,1,1] [2,2,2,2,2,2,2,2,1] = (-630 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],-210),([7,2,2,1,1,1,1],105),([7,3,1,1,1,1,1],-105),([7,3,3,1,1],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x27306,node32064x27306,node32320x27306,node29248x27306,by simp⟩

theorem node21056x27306 : directEndpoint [7,3,3,2] [2,2,2,2,2,2,2,1] = (-126 : ℤ) := by
  refine certified_endpoint [([5,3,3,2],-45),([7,2,2,2],36),([7,3,3],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5264x6826,node5440x6826,node4672x6826,by simp⟩

theorem node86592x109226 : directEndpoint [7,3,3,2,2] [2,2,2,2,2,2,2,2,1] = (-672 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],-210),([7,2,2,2,2],126),([7,3,3,1,1],210),([7,3,3,2],-126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x27306,node21824x27306,node29248x27306,node21056x27306,by simp⟩

theorem node479808x436906 : directEndpoint [7,3,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,1] = (2268 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,1,1],630),([7,2,2,2,2,1,1],-336),([7,3,3,1,1,1,1],-630),([7,3,3,2,2],-672)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node119952x109226,node120128x109226,node127552x109226,node86592x109226,by simp⟩

theorem node6208x6826 : directEndpoint [7,5,1] [2,2,2,2,2,2,1] = (-20 : ℤ) := by
  decide +kernel

theorem node30784x27306 : directEndpoint [7,5,1,1,1] [2,2,2,2,2,2,2,1] = (105 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1],45),([7,3,1,1,1],40),([7,5,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7696x6826,node7744x6826,node6208x6826,by simp⟩

theorem node129088x109226 : directEndpoint [7,5,1,1,1,1,1] [2,2,2,2,2,2,2,2,1] = (-336 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1],-126),([7,3,1,1,1,1,1],-105),([7,5,1,1,1],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32272x27306,node32320x27306,node30784x27306,by simp⟩

theorem node18496x27306 : directEndpoint [7,5,3] [2,2,2,2,2,2,2,1] = (-105 : ℤ) := by
  decide +kernel

theorem node116800x109226 : directEndpoint [7,5,3,1,1] [2,2,2,2,2,2,2,2,1] = (630 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1],210),([7,3,3,1,1],210),([7,5,1,1,1],105),([7,5,3],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29200x27306,node29248x27306,node30784x27306,node18496x27306,by simp⟩

theorem node510016x436906 : directEndpoint [7,5,3,1,1,1,1] [2,2,2,2,2,2,2,2,2,1] = (-2268 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1,1,1],-672),([7,3,3,1,1,1,1],-630),([7,5,1,1,1,1,1],-336),([7,5,3,1,1],630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127504x109226,node127552x109226,node129088x109226,node116800x109226,by simp⟩

theorem node84032x109226 : directEndpoint [7,5,3,2] [2,2,2,2,2,2,2,2,1] = (-336 : ℤ) := by
  refine certified_endpoint [([5,5,3,2],-105),([7,3,3,2],-126),([7,5,3],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21008x27306,node21056x27306,node18496x27306,by simp⟩

theorem node346176x436906 : directEndpoint [7,5,3,2,2] [2,2,2,2,2,2,2,2,2,1] = (-2268 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2],-630),([7,3,3,2,2],-672),([7,5,3,1,1],630),([7,5,3,2],-336)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86544x109226,node86592x109226,node116800x109226,node84032x109226,by simp⟩

theorem node1919040x1747626 : directEndpoint [7,5,3,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,1] = (9072 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,1,1],2268),([7,3,3,2,2,1,1],2268),([7,5,3,1,1,1,1],-2268),([7,5,3,2,2],-2268)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479760x436906,node479808x436906,node510016x436906,node346176x436906,by simp⟩

theorem node15239232x13981012 : directEndpoint [7,5,4,4,2,1,1] [3,2,2,2,2,2,2,2,2,2,2,1] = (-9072 : ℤ) := by
  refine certified_endpoint [([7,5,3,2,2,1,1],9072)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1919040x1747626,by simp⟩

theorem pass13981012 : sourceCheck [3,2,2,2,2,2,2,2,2,2,2,1] = true := by
  simp only [sourceCheck,sourceHint,source,node15239232x13981012]
  decide +kernel

#print axioms pass13981012
end
end KiwiLean.S0047.FiniteAtlas24
