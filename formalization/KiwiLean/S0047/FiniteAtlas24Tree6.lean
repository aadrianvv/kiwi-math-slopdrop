import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas24Data
import KiwiLean.S0047.FiniteAtlas24Tree5

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas24
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node7508x8190 : directEndpoint [3,2,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-880 : ℤ) := by
  decide +kernel

theorem node7972x8190 : directEndpoint [3,3,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-825 : ℤ) := by
  decide +kernel

theorem node5412x8190 : directEndpoint [3,3,3,2,2] [2,1,1,1,1,1,1,1,1,1,1,1] = (-528 : ℤ) := by
  decide +kernel

theorem node29988x32762 : directEndpoint [3,3,3,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (2233 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,1,1],-880),([3,3,3,1,1,1,1],-825),([3,3,3,2,2],-528)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7508x8190,node7972x8190,node5412x8190,by simp⟩

theorem node8016x8190 : directEndpoint [5,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-1200 : ℤ) := by
  decide +kernel

theorem node5456x8190 : directEndpoint [5,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1] = (-385 : ℤ) := by
  decide +kernel

theorem node30032x32762 : directEndpoint [5,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (705 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,1,1],-880),([5,2,2,1,1,1,1],-1200),([5,2,2,2,2],-385)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7508x8190,node8016x8190,node5456x8190,by simp⟩

theorem node8080x8190 : directEndpoint [5,3,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-945 : ℤ) := by
  decide +kernel

theorem node7312x8190 : directEndpoint [5,3,3,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node31888x32762 : directEndpoint [5,3,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-570 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],-825),([5,2,2,1,1,1,1],-1200),([5,3,1,1,1,1,1],-945),([5,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x8190,node8016x8190,node8080x8190,node7312x8190,by simp⟩

theorem node5264x8190 : directEndpoint [5,3,3,2] [2,1,1,1,1,1,1,1,1,1,1,1] = (297 : ℤ) := by
  decide +kernel

theorem node21648x32762 : directEndpoint [5,3,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (154 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],-528),([5,2,2,2,2],-385),([5,3,3,1,1],0),([5,3,3,2],297)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x8190,node5456x8190,node7312x8190,node5264x8190,by simp⟩

theorem node119952x131050 : directEndpoint [5,3,3,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (1944 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,1,1],2233),([5,2,2,2,2,1,1],705),([5,3,3,1,1,1,1],-570),([5,3,3,2,2],154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29988x32762,node30032x32762,node31888x32762,node21648x32762,by simp⟩

theorem node8128x8190 : directEndpoint [7,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node7488x8190 : directEndpoint [7,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (945 : ℤ) := by
  decide +kernel

theorem node32064x32762 : directEndpoint [7,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-2145 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1],-1200),([7,1,1,1,1,1,1],0),([7,2,2,1,1],945)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8016x8190,node8128x8190,node7488x8190,by simp⟩

theorem node21824x32762 : directEndpoint [7,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-714 : ℤ) := by
  decide +kernel

theorem node120128x131050 : directEndpoint [7,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (3564 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1],705),([7,2,2,1,1,1,1],-2145),([7,2,2,2,2],-714)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30032x32762,node32064x32762,node21824x32762,by simp⟩

theorem node7744x8190 : directEndpoint [7,3,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (1200 : ℤ) := by
  decide +kernel

theorem node32320x32762 : directEndpoint [7,3,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-2145 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1],-945),([7,1,1,1,1,1,1],0),([7,3,1,1,1],1200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8080x8190,node8128x8190,node7744x8190,by simp⟩

theorem node29248x32762 : directEndpoint [7,3,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-570 : ℤ) := by
  decide +kernel

theorem node127552x131050 : directEndpoint [7,3,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],-570),([7,2,2,1,1,1,1],-2145),([7,3,1,1,1,1,1],-2145),([7,3,3,1,1],-570)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x32762,node32064x32762,node32320x32762,node29248x32762,by simp⟩

theorem node21056x32762 : directEndpoint [7,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (506 : ℤ) := by
  decide +kernel

theorem node86592x131050 : directEndpoint [7,3,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (1944 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],154),([7,2,2,2,2],-714),([7,3,3,1,1],-570),([7,3,3,2],506)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x32762,node21824x32762,node29248x32762,node21056x32762,by simp⟩

theorem node479808x524202 : directEndpoint [7,3,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-3564 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,1,1],1944),([7,2,2,2,2,1,1],3564),([7,3,3,1,1,1,1],0),([7,3,3,2,2],1944)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node119952x131050,node120128x131050,node127552x131050,node86592x131050,by simp⟩

theorem node8072x8190 : directEndpoint [4,4,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-616 : ℤ) := by
  decide +kernel

theorem node7304x8190 : directEndpoint [4,4,3,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-297 : ℤ) := by
  decide +kernel

theorem node31880x32762 : directEndpoint [4,4,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (506 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],-825),([4,4,1,1,1,1,1],-616),([4,4,3,1,1],-297)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x8190,node8072x8190,node7304x8190,by simp⟩

theorem node7696x8190 : directEndpoint [5,5,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (385 : ℤ) := by
  decide +kernel

theorem node32272x32762 : directEndpoint [5,5,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-714 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1],-616),([5,3,1,1,1,1,1],-945),([5,5,1,1,1],385)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8072x8190,node8080x8190,node7696x8190,by simp⟩

theorem node29200x32762 : directEndpoint [5,5,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (154 : ℤ) := by
  decide +kernel

theorem node127504x131050 : directEndpoint [5,5,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1944 : ℤ) := by
  refine certified_endpoint [([4,4,3,1,1,1,1],506),([5,3,3,1,1,1,1],-570),([5,5,1,1,1,1,1],-714),([5,5,3,1,1],154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31880x32762,node31888x32762,node32272x32762,node29200x32762,by simp⟩

theorem node30784x32762 : directEndpoint [7,5,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (705 : ℤ) := by
  decide +kernel

theorem node129088x131050 : directEndpoint [7,5,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-3564 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1],-714),([7,3,1,1,1,1,1],-2145),([7,5,1,1,1],705)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32272x32762,node32320x32762,node30784x32762,by simp⟩

theorem node18496x32762 : directEndpoint [7,5,3] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (2233 : ℤ) := by
  decide +kernel

theorem node116800x131050 : directEndpoint [7,5,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1944 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1],154),([7,3,3,1,1],-570),([7,5,1,1,1],705),([7,5,3],2233)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29200x32762,node29248x32762,node30784x32762,node18496x32762,by simp⟩

theorem node510016x524202 : directEndpoint [7,5,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-3564 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1,1,1],-1944),([7,3,3,1,1,1,1],0),([7,5,1,1,1,1,1],-3564),([7,5,3,1,1],-1944)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127504x131050,node127552x131050,node129088x131050,node116800x131050,by simp⟩

theorem node15239232x16774480 : directEndpoint [7,5,4,4,2,1,1] [5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-7128 : ℤ) := by
  refine certified_endpoint [([7,3,3,2,2,1,1],-3564),([7,5,3,1,1,1,1],-3564)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479808x524202,node510016x524202,by simp⟩

theorem pass16774480 : sourceCheck [5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node15239232x16774480]
  decide +kernel

theorem node21648x32682 : directEndpoint [5,3,3,2,2] [2,2,2,2,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],-24),([5,2,2,2,2],63),([5,3,3,1,1],0),([5,3,3,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x8170,node5456x8170,node7312x8170,node5264x8170,by simp⟩

theorem node119952x130730 : directEndpoint [5,3,3,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (540 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,1,1],141),([5,2,2,2,2,1,1],-255),([5,3,3,1,1,1,1],-102),([5,3,3,2,2],-42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29988x32682,node30032x32682,node31888x32682,node21648x32682,by simp⟩

theorem node86592x130730 : directEndpoint [7,3,3,2,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (24 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],-42),([7,2,2,2,2],126),([7,3,3,1,1],-102),([7,3,3,2],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x32682,node21824x32682,node29248x32682,node21056x32682,by simp⟩

theorem node479808x522922 : directEndpoint [7,3,3,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (1080 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,1,1],540),([7,2,2,2,2,1,1],-564),([7,3,3,1,1,1,1],0),([7,3,3,2,2],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node119952x130730,node120128x130730,node127552x130730,node86592x130730,by simp⟩

theorem node4624x8170 : directEndpoint [5,5,3] [2,2,2,1,1,1,1,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem node29200x32682 : directEndpoint [5,5,3,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  refine certified_endpoint [([4,4,3,1,1],-45),([5,3,3,1,1],0),([5,5,1,1,1],-63),([5,5,3],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7304x8170,node7312x8170,node7696x8170,node4624x8170,by simp⟩

theorem node127504x130730 : directEndpoint [5,5,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([4,4,3,1,1,1,1],90),([5,3,3,1,1,1,1],-102),([5,5,1,1,1,1,1],126),([5,5,3,1,1],-42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31880x32682,node31888x32682,node32272x32682,node29200x32682,by simp⟩

theorem node116800x130730 : directEndpoint [7,5,3,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-540 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1],-42),([7,3,3,1,1],-102),([7,5,1,1,1],-255),([7,5,3],141)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29200x32682,node29248x32682,node30784x32682,node18496x32682,by simp⟩

theorem node510016x522922 : directEndpoint [7,5,3,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (1080 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1,1,1],-24),([7,3,3,1,1,1,1],0),([7,5,1,1,1,1,1],564),([7,5,3,1,1],-540)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127504x130730,node127552x130730,node129088x130730,node116800x130730,by simp⟩

theorem node15239232x16733520 : directEndpoint [7,5,4,4,2,1,1] [5,2,2,2,2,2,2,1,1,1,1,1,1,1] = (2160 : ℤ) := by
  refine certified_endpoint [([7,3,3,2,2,1,1],1080),([7,5,3,1,1,1,1],1080)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479808x522922,node510016x522922,by simp⟩

theorem pass16733520 : sourceCheck [5,2,2,2,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node15239232x16733520]
  decide +kernel

theorem node7508x7850 : directEndpoint [3,2,2,2,2,1,1] [2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node2004x1962 : directEndpoint [3,2,2,1,1,1,1] [2,2,2,2,1,1,1] = (-2 : ℤ) := by
  decide +kernel

theorem node2020x1962 : directEndpoint [3,3,1,1,1,1,1] [2,2,2,2,1,1,1] = (9 : ℤ) := by
  decide +kernel

theorem node1828x1962 : directEndpoint [3,3,3,1,1] [2,2,2,2,1,1,1] = (-4 : ℤ) := by
  decide +kernel

theorem node7972x7850 : directEndpoint [3,3,3,1,1,1,1] [2,2,2,2,2,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],-2),([3,3,1,1,1,1,1],9),([3,3,3,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x1962,node2020x1962,node1828x1962,by simp⟩

theorem node5412x7850 : directEndpoint [3,3,3,2,2] [2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node29988x31402 : directEndpoint [3,3,3,2,2,1,1] [2,2,2,2,2,2,1,1,1] = (-15 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,1,1],0),([3,3,3,1,1,1,1],15),([3,3,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7508x7850,node7972x7850,node5412x7850,by simp⟩

theorem node2032x1962 : directEndpoint [5,1,1,1,1,1,1] [2,2,2,2,1,1,1] = (2 : ℤ) := by
  decide +kernel

theorem node1872x1962 : directEndpoint [5,2,2,1,1] [2,2,2,2,1,1,1] = (-4 : ℤ) := by
  decide +kernel

theorem node8016x7850 : directEndpoint [5,2,2,1,1,1,1] [2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],-2),([5,1,1,1,1,1,1],2),([5,2,2,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x1962,node2032x1962,node1872x1962,by simp⟩

theorem node5456x7850 : directEndpoint [5,2,2,2,2] [2,2,2,2,2,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node30032x31402 : directEndpoint [5,2,2,2,2,1,1] [2,2,2,2,2,2,1,1,1] = (-15 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,1,1],0),([5,2,2,1,1,1,1],0),([5,2,2,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7508x7850,node8016x7850,node5456x7850,by simp⟩

theorem node1936x1962 : directEndpoint [5,3,1,1,1] [2,2,2,2,1,1,1] = (-4 : ℤ) := by
  decide +kernel

theorem node8080x7850 : directEndpoint [5,3,1,1,1,1,1] [2,2,2,2,2,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],9),([5,1,1,1,1,1,1],2),([5,3,1,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x1962,node2032x1962,node1936x1962,by simp⟩

theorem node7312x7850 : directEndpoint [5,3,3,1,1] [2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node31888x31402 : directEndpoint [5,3,3,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],15),([5,2,2,1,1,1,1],0),([5,3,1,1,1,1,1],15),([5,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x7850,node8016x7850,node8080x7850,node7312x7850,by simp⟩

theorem node5264x7850 : directEndpoint [5,3,3,2] [2,2,2,2,2,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node21648x31402 : directEndpoint [5,3,3,2,2] [2,2,2,2,2,2,1,1,1] = (-30 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],0),([5,2,2,2,2],15),([5,3,3,1,1],0),([5,3,3,2],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x7850,node5456x7850,node7312x7850,node5264x7850,by simp⟩

theorem node119952x125610 : directEndpoint [5,3,3,2,2,1,1] [2,2,2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,1,1],-15),([5,2,2,2,2,1,1],-15),([5,3,3,1,1,1,1],30),([5,3,3,2,2],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29988x31402,node30032x31402,node31888x31402,node21648x31402,by simp⟩

theorem node8128x7850 : directEndpoint [7,1,1,1,1,1,1] [2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node7488x7850 : directEndpoint [7,2,2,1,1] [2,2,2,2,2,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node32064x31402 : directEndpoint [7,2,2,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1],0),([7,1,1,1,1,1,1],0),([7,2,2,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8016x7850,node8128x7850,node7488x7850,by simp⟩

theorem node5440x7850 : directEndpoint [7,2,2,2] [2,2,2,2,2,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem node21824x31402 : directEndpoint [7,2,2,2,2] [2,2,2,2,2,2,1,1,1] = (54 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],15),([7,2,2,1,1],-15),([7,2,2,2],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x7850,node7488x7850,node5440x7850,by simp⟩

theorem node120128x125610 : directEndpoint [7,2,2,2,2,1,1] [2,2,2,2,2,2,2,1,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1],-15),([7,2,2,1,1,1,1],15),([7,2,2,2,2],54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30032x31402,node32064x31402,node21824x31402,by simp⟩

theorem node7744x7850 : directEndpoint [7,3,1,1,1] [2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node32320x31402 : directEndpoint [7,3,1,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1],15),([7,1,1,1,1,1,1],0),([7,3,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8080x7850,node8128x7850,node7744x7850,by simp⟩

theorem node4672x7850 : directEndpoint [7,3,3] [2,2,2,2,2,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node29248x31402 : directEndpoint [7,3,3,1,1] [2,2,2,2,2,2,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],0),([7,2,2,1,1],-15),([7,3,1,1,1],0),([7,3,3],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x7850,node7488x7850,node7744x7850,node4672x7850,by simp⟩

theorem node127552x125610 : directEndpoint [7,3,3,1,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],30),([7,2,2,1,1,1,1],15),([7,3,1,1,1,1,1],15),([7,3,3,1,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x31402,node32064x31402,node32320x31402,node29248x31402,by simp⟩

theorem node21056x31402 : directEndpoint [7,3,3,2] [2,2,2,2,2,2,1,1,1] = (-54 : ℤ) := by
  refine certified_endpoint [([5,3,3,2],-15),([7,2,2,2],24),([7,3,3],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5264x7850,node5440x7850,node4672x7850,by simp⟩

theorem node86592x125610 : directEndpoint [7,3,3,2,2] [2,2,2,2,2,2,2,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],-30),([7,2,2,2,2],54),([7,3,3,1,1],30),([7,3,3,2],-54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x31402,node21824x31402,node29248x31402,node21056x31402,by simp⟩

theorem node479808x502442 : directEndpoint [7,3,3,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,1,1],0),([7,2,2,2,2,1,1],-84),([7,3,3,1,1,1,1],0),([7,3,3,2,2],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node119952x125610,node120128x125610,node127552x125610,node86592x125610,by simp⟩

theorem node2024x1962 : directEndpoint [4,2,1,1,1,1,1] [2,2,2,2,1,1,1] = (-6 : ℤ) := by
  decide +kernel

theorem node1928x1962 : directEndpoint [4,4,1,1,1] [2,2,2,2,1,1,1] = (9 : ℤ) := by
  decide +kernel

theorem node8072x7850 : directEndpoint [4,4,1,1,1,1,1] [2,2,2,2,2,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],9),([4,2,1,1,1,1,1],-6),([4,4,1,1,1],9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x1962,node2024x1962,node1928x1962,by simp⟩

theorem node7304x7850 : directEndpoint [4,4,3,1,1] [2,2,2,2,2,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node31880x31402 : directEndpoint [4,4,3,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (-54 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],15),([4,4,1,1,1,1,1],-24),([4,4,3,1,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x7850,node8072x7850,node7304x7850,by simp⟩

theorem node7696x7850 : directEndpoint [5,5,1,1,1] [2,2,2,2,2,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node32272x31402 : directEndpoint [5,5,1,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (54 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1],-24),([5,3,1,1,1,1,1],15),([5,5,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8072x7850,node8080x7850,node7696x7850,by simp⟩

theorem node4624x7850 : directEndpoint [5,5,3] [2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node29200x31402 : directEndpoint [5,5,3,1,1] [2,2,2,2,2,2,1,1,1] = (-30 : ℤ) := by
  refine certified_endpoint [([4,4,3,1,1],15),([5,3,3,1,1],0),([5,5,1,1,1],-15),([5,5,3],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7304x7850,node7312x7850,node7696x7850,node4624x7850,by simp⟩

theorem node127504x125610 : directEndpoint [5,5,3,1,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (168 : ℤ) := by
  refine certified_endpoint [([4,4,3,1,1,1,1],-54),([5,3,3,1,1,1,1],30),([5,5,1,1,1,1,1],54),([5,5,3,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31880x31402,node31888x31402,node32272x31402,node29200x31402,by simp⟩

theorem node6208x7850 : directEndpoint [7,5,1] [2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node30784x31402 : directEndpoint [7,5,1,1,1] [2,2,2,2,2,2,1,1,1] = (-15 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1],-15),([7,3,1,1,1],0),([7,5,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7696x7850,node7744x7850,node6208x7850,by simp⟩

theorem node129088x125610 : directEndpoint [7,5,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1],54),([7,3,1,1,1,1,1],15),([7,5,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32272x31402,node32320x31402,node30784x31402,by simp⟩

theorem node18496x31402 : directEndpoint [7,5,3] [2,2,2,2,2,2,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node116800x125610 : directEndpoint [7,5,3,1,1] [2,2,2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1],-30),([7,3,3,1,1],30),([7,5,1,1,1],-15),([7,5,3],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29200x31402,node29248x31402,node30784x31402,node18496x31402,by simp⟩

theorem node510016x502442 : directEndpoint [7,5,3,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1,1,1],168),([7,3,3,1,1,1,1],0),([7,5,1,1,1,1,1],84),([7,5,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127504x125610,node127552x125610,node129088x125610,node116800x125610,by simp⟩

theorem node15239232x16078160 : directEndpoint [7,5,4,4,2,1,1] [5,2,2,2,2,2,2,2,2,1,1,1] = (504 : ℤ) := by
  refine certified_endpoint [([7,3,3,2,2,1,1],252),([7,5,3,1,1,1,1],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node479808x502442,node510016x502442,by simp⟩

theorem pass16078160 : sourceCheck [5,2,2,2,2,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node15239232x16078160]
  decide +kernel

#print axioms pass16078160
end
end KiwiLean.S0047.FiniteAtlas24
