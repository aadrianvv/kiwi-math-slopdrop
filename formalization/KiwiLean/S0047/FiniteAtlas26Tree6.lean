import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas26Data
import KiwiLean.S0047.FiniteAtlas26Tree5

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas26
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node6826x8170 : directEndpoint [2,2,2,2,2,2,1] [2,2,2,1,1,1,1,1,1,1] = (-29 : ℤ) := by
  decide +kernel

theorem node1962x2042 : directEndpoint [2,2,2,2,1,1,1] [2,2,1,1,1,1,1,1,1] = (29 : ℤ) := by
  decide +kernel

theorem node2020x2042 : directEndpoint [3,3,1,1,1,1,1] [2,2,1,1,1,1,1,1,1] = (21 : ℤ) := by
  decide +kernel

theorem node1700x2042 : directEndpoint [3,3,2,2,1] [2,2,1,1,1,1,1,1,1] = (34 : ℤ) := by
  decide +kernel

theorem node7844x8170 : directEndpoint [3,3,2,2,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1],29),([3,3,1,1,1,1,1],21),([3,3,2,2,1],34)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1962x2042,node2020x2042,node1700x2042,by simp⟩

theorem node27300x32682 : directEndpoint [3,3,2,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1] = (113 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1],-29),([3,3,2,2,1,1,1],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6826x8170,node7844x8170,by simp⟩

theorem node2004x2042 : directEndpoint [3,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1] = (50 : ℤ) := by
  decide +kernel

theorem node1828x2042 : directEndpoint [3,3,3,1,1] [2,2,1,1,1,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem node7972x8170 : directEndpoint [3,3,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-45 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],50),([3,3,1,1,1,1,1],21),([3,3,3,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x2042,node2020x2042,node1828x2042,by simp⟩

theorem node6436x8170 : directEndpoint [3,3,3,3,1] [2,2,2,1,1,1,1,1,1,1] = (-18 : ℤ) := by
  decide +kernel

theorem node31012x32682 : directEndpoint [3,3,3,3,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (57 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1],-84),([3,3,3,1,1,1,1],-45),([3,3,3,3,1],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7844x8170,node7972x8170,node6436x8170,by simp⟩

theorem node108836x130730 : directEndpoint [3,3,3,3,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-170 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1],113),([3,3,3,3,1,1,1],57)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27300x32682,node31012x32682,by simp⟩

theorem node2024x2042 : directEndpoint [4,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1] = (6 : ℤ) := by
  decide +kernel

theorem node1704x2042 : directEndpoint [4,2,2,2,1] [2,2,1,1,1,1,1,1,1] = (7 : ℤ) := by
  decide +kernel

theorem node7848x8170 : directEndpoint [4,2,2,2,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1],29),([4,2,1,1,1,1,1],6),([4,2,2,2,1],7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1962x2042,node2024x2042,node1704x2042,by simp⟩

theorem node27304x32682 : directEndpoint [4,2,2,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1] = (-45 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1],-29),([4,2,2,2,1,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6826x8170,node7848x8170,by simp⟩

theorem node1928x2042 : directEndpoint [4,4,1,1,1] [2,2,1,1,1,1,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node8072x8170 : directEndpoint [4,4,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],21),([4,2,1,1,1,1,1],6),([4,4,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x2042,node2024x2042,node1928x2042,by simp⟩

theorem node6792x8170 : directEndpoint [4,4,2,2,1] [2,2,2,1,1,1,1,1,1,1] = (-12 : ℤ) := by
  decide +kernel

theorem node31368x32682 : directEndpoint [4,4,2,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1],-84),([4,2,2,2,1,1,1],16),([4,4,1,1,1,1,1],0),([4,4,2,2,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7844x8170,node7848x8170,node8072x8170,node6792x8170,by simp⟩

theorem node109192x130730 : directEndpoint [4,4,2,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-270 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1],113),([4,2,2,2,2,2,1],-45),([4,4,2,2,1,1,1],112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27300x32682,node27304x32682,node31368x32682,by simp⟩

theorem node7304x8170 : directEndpoint [4,4,3,1,1] [2,2,2,1,1,1,1,1,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem node31880x32682 : directEndpoint [4,4,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],-45),([4,4,1,1,1,1,1],0),([4,4,3,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x8170,node8072x8170,node7304x8170,by simp⟩

theorem node25736x32682 : directEndpoint [4,4,3,3,1] [2,2,2,2,1,1,1,1,1,1,1] = (-15 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1],-18),([4,4,2,2,1],-12),([4,4,3,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6436x8170,node6792x8170,node7304x8170,by simp⟩

theorem node124040x130730 : directEndpoint [4,4,3,3,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-64 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1],57),([4,4,2,2,1,1,1],112),([4,4,3,1,1,1,1],90),([4,4,3,3,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31012x32682,node31368x32682,node31880x32682,node25736x32682,by simp⟩

theorem node435336x522922 : directEndpoint [4,4,3,3,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (504 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1],-170),([4,4,2,2,2,2,1],-270),([4,4,3,3,1,1,1],-64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108836x130730,node109192x130730,node124040x130730,by simp⟩

theorem node6728x8170 : directEndpoint [4,3,3,2,1] [2,2,2,1,1,1,1,1,1,1] = (-7 : ℤ) := by
  decide +kernel

theorem node31304x32682 : directEndpoint [4,3,3,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-9 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,1,1,1],16),([4,3,3,2,1],-7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7848x8170,node6728x8170,by simp⟩

theorem node109128x130730 : directEndpoint [4,3,3,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (54 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1],-45),([4,3,3,2,1,1,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27304x32682,node31304x32682,by simp⟩

theorem node26760x32682 : directEndpoint [4,4,4,2,1] [2,2,2,2,1,1,1,1,1,1,1] = (-5 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,1],-7),([4,4,2,2,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6728x8170,node6792x8170,by simp⟩

theorem node125064x130730 : directEndpoint [4,4,4,2,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,1,1,1],-9),([4,4,2,2,1,1,1],112),([4,4,4,2,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31304x32682,node31368x32682,node26760x32682,by simp⟩

theorem node436360x522922 : directEndpoint [4,4,4,2,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-450 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],54),([4,4,2,2,2,2,1],-270),([4,4,4,2,1,1,1],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x130730,node109192x130730,node125064x130730,by simp⟩

theorem node100488x130730 : directEndpoint [4,4,4,4,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1],-15),([4,4,4,2,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25736x32682,node26760x32682,by simp⟩

theorem node493704x522922 : directEndpoint [4,4,4,4,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1,1,1],-64),([4,4,4,2,1,1,1],126),([4,4,4,4,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124040x130730,node125064x130730,node100488x130730,by simp⟩

theorem node1738888x2091690 : directEndpoint [4,4,4,4,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-1134 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,2,1],504),([4,4,4,2,2,2,1],-450),([4,4,4,4,1,1,1],180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435336x522922,node436360x522922,node493704x522922,by simp⟩

theorem node2032x2042 : directEndpoint [5,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1] = (-14 : ℤ) := by
  decide +kernel

theorem node1936x2042 : directEndpoint [5,3,1,1,1] [2,2,1,1,1,1,1,1,1] = (-56 : ℤ) := by
  decide +kernel

theorem node8080x8170 : directEndpoint [5,3,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (63 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],21),([5,1,1,1,1,1,1],-14),([5,3,1,1,1],-56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x2042,node2032x2042,node1936x2042,by simp⟩

theorem node6800x8170 : directEndpoint [5,3,2,2,1] [2,2,2,1,1,1,1,1,1,1] = (90 : ℤ) := by
  decide +kernel

theorem node31376x32682 : directEndpoint [5,3,2,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-237 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1],-84),([5,3,1,1,1,1,1],63),([5,3,2,2,1],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7844x8170,node8080x8170,node6800x8170,by simp⟩

theorem node109200x130730 : directEndpoint [5,3,2,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (350 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1],113),([5,3,2,2,1,1,1],-237)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27300x32682,node31376x32682,by simp⟩

theorem node1872x2042 : directEndpoint [5,2,2,1,1] [2,2,1,1,1,1,1,1,1] = (-56 : ℤ) := by
  decide +kernel

theorem node8016x8170 : directEndpoint [5,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],50),([5,1,1,1,1,1,1],-14),([5,2,2,1,1],-56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x2042,node2032x2042,node1872x2042,by simp⟩

theorem node7312x8170 : directEndpoint [5,3,3,1,1] [2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node31888x32682 : directEndpoint [5,3,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-102 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],-45),([5,2,2,1,1,1,1],120),([5,3,1,1,1,1,1],63),([5,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x8170,node8016x8170,node8080x8170,node7312x8170,by simp⟩

theorem node25744x32682 : directEndpoint [5,3,3,3,1] [2,2,2,2,1,1,1,1,1,1,1] = (-108 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1],-18),([5,3,2,2,1],90),([5,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6436x8170,node6800x8170,node7312x8170,by simp⟩

theorem node124048x130730 : directEndpoint [5,3,3,3,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (300 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1],57),([5,3,2,2,1,1,1],-237),([5,3,3,1,1,1,1],-102),([5,3,3,3,1],-108)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31012x32682,node31376x32682,node31888x32682,node25744x32682,by simp⟩

theorem node435344x522922 : directEndpoint [5,3,3,3,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-820 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1],-170),([5,3,2,2,2,2,1],350),([5,3,3,3,1,1,1],300)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108836x130730,node109200x130730,node124048x130730,by simp⟩

theorem node7696x8170 : directEndpoint [5,5,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-63 : ℤ) := by
  decide +kernel

theorem node32272x32682 : directEndpoint [5,5,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1],0),([5,3,1,1,1,1,1],63),([5,5,1,1,1],-63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8072x8170,node8080x8170,node7696x8170,by simp⟩

theorem node27152x32682 : directEndpoint [5,5,2,2,1] [2,2,2,2,1,1,1,1,1,1,1] = (165 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1],-12),([5,3,2,2,1],90),([5,5,1,1,1],-63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6792x8170,node6800x8170,node7696x8170,by simp⟩

theorem node125456x130730 : directEndpoint [5,5,2,2,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-640 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1,1],112),([5,3,2,2,1,1,1],-237),([5,5,1,1,1,1,1],126),([5,5,2,2,1],165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31368x32682,node31376x32682,node32272x32682,node27152x32682,by simp⟩

theorem node436752x522922 : directEndpoint [5,5,2,2,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (1260 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1],-270),([5,3,2,2,2,2,1],350),([5,5,2,2,1,1,1],-640)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109192x130730,node109200x130730,node125456x130730,by simp⟩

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

theorem node102928x130730 : directEndpoint [5,5,3,3,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-300 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1],-15),([5,3,3,3,1],-108),([5,5,2,2,1],165),([5,5,3,1,1],-42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25736x32682,node25744x32682,node27152x32682,node29200x32682,by simp⟩

theorem node496144x522922 : directEndpoint [5,5,3,3,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (1280 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1,1,1],-64),([5,3,3,3,1,1,1],300),([5,5,2,2,1,1,1],-640),([5,5,3,1,1,1,1],-24),([5,5,3,3,1],-300)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124040x130730,node124048x130730,node125456x130730,node127504x130730,node102928x130730,by simp⟩

theorem node1741328x2091690 : directEndpoint [5,5,3,3,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-3864 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,2,1],504),([5,3,3,3,2,2,1],-820),([5,5,2,2,2,2,1],1260),([5,5,3,3,1,1,1],1280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435336x522922,node435344x522922,node436752x522922,node496144x522922,by simp⟩

theorem node107024x130730 : directEndpoint [5,5,4,2,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (170 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,1],-5),([5,5,2,2,1],165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node26760x32682,node27152x32682,by simp⟩

theorem node500240x522922 : directEndpoint [5,5,4,2,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-936 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,1,1,1],126),([5,5,2,2,1,1,1],-640),([5,5,4,2,1],170)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node125064x130730,node125456x130730,node107024x130730,by simp⟩

theorem node1745424x2091690 : directEndpoint [5,5,4,2,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (2646 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,2,2,1],-450),([5,5,2,2,2,2,1],1260),([5,5,4,2,1,1,1],-936)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node436360x522922,node436752x522922,node500240x522922,by simp⟩

theorem node401936x522922 : directEndpoint [5,5,4,4,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (460 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,1],10),([5,5,3,3,1],-300),([5,5,4,2,1],170)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node100488x130730,node102928x130730,node107024x130730,by simp⟩

theorem node1974800x2091690 : directEndpoint [5,5,4,4,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-2856 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,1,1,1],180),([5,5,3,3,1,1,1],1280),([5,5,4,2,1,1,1],-936),([5,5,4,4,1],460)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node493704x522922,node496144x522922,node500240x522922,node401936x522922,by simp⟩

theorem node6955536x8366762 : directEndpoint [5,5,4,4,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (10500 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2,2,1],-1134),([5,5,3,3,2,2,1],-3864),([5,5,4,2,2,2,1],2646),([5,5,4,4,1,1,1],-2856)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1738888x2091690,node1741328x2091690,node1745424x2091690,node1974800x2091690,by simp⟩

theorem node1745984x2091690 : directEndpoint [7,4,3,2,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node2003008x2091690 : directEndpoint [7,6,3,2,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node6983744x8366762 : directEndpoint [7,6,3,2,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([7,4,3,2,2,2,1],0),([7,6,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1745984x2091690,node2003008x2091690,by simp⟩

theorem node5456x8170 : directEndpoint [5,2,2,2,2] [2,2,2,1,1,1,1,1,1,1] = (63 : ℤ) := by
  decide +kernel

theorem node7440x8170 : directEndpoint [5,4,2,1,1] [2,2,2,1,1,1,1,1,1,1] = (-90 : ℤ) := by
  decide +kernel

theorem node5392x8170 : directEndpoint [5,4,2,2] [2,2,2,1,1,1,1,1,1,1] = (12 : ℤ) := by
  decide +kernel

theorem node21776x32682 : directEndpoint [5,4,2,2,2] [2,2,2,2,1,1,1,1,1,1,1] = (165 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],63),([5,4,2,1,1],-90),([5,4,2,2],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8170,node7440x8170,node5392x8170,by simp⟩

theorem node18704x32682 : directEndpoint [5,4,3,3] [2,2,2,2,1,1,1,1,1,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem node84240x130730 : directEndpoint [5,4,3,3,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (-170 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],165),([5,4,3,3],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x32682,node18704x32682,by simp⟩

theorem node5412x8170 : directEndpoint [3,3,3,2,2] [2,2,2,1,1,1,1,1,1,1] = (-24 : ℤ) := by
  decide +kernel

theorem node5264x8170 : directEndpoint [5,3,3,2] [2,2,2,1,1,1,1,1,1,1] = (45 : ℤ) := by
  decide +kernel

theorem node21648x32682 : directEndpoint [5,3,3,2,2] [2,2,2,2,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],-24),([5,2,2,2,2],63),([5,3,3,1,1],0),([5,3,3,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x8170,node5456x8170,node7312x8170,node5264x8170,by simp⟩

theorem node4368x8170 : directEndpoint [5,4,4] [2,2,2,1,1,1,1,1,1,1] = (18 : ℤ) := by
  decide +kernel

theorem node28944x32682 : directEndpoint [5,4,4,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-108 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],0),([5,4,2,1,1],-90),([5,4,4],18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8170,node7440x8170,node4368x8170,by simp⟩

theorem node20752x32682 : directEndpoint [5,4,4,2] [2,2,2,2,1,1,1,1,1,1,1] = (-15 : ℤ) := by
  refine certified_endpoint [([5,3,3,2],45),([5,4,2,2],12),([5,4,4],18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5264x8170,node5392x8170,node4368x8170,by simp⟩

theorem node86288x130730 : directEndpoint [5,4,4,2,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (300 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],-42),([5,4,2,2,2],165),([5,4,4,1,1],-108),([5,4,4,2],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x32682,node21776x32682,node28944x32682,node20752x32682,by simp⟩

theorem node69904x130730 : directEndpoint [5,4,4,4] [2,2,2,2,2,1,1,1,1,1,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([5,4,3,3],-5),([5,4,4,2],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18704x32682,node20752x32682,by simp⟩

theorem node332048x522922 : directEndpoint [5,4,4,4,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (460 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2],-170),([5,4,4,2,2],300),([5,4,4,4],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84240x130730,node86288x130730,node69904x130730,by simp⟩

theorem node7488x8170 : directEndpoint [7,2,2,1,1] [2,2,2,1,1,1,1,1,1,1] = (-63 : ℤ) := by
  decide +kernel

theorem node5440x8170 : directEndpoint [7,2,2,2] [2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node21824x32682 : directEndpoint [7,2,2,2,2] [2,2,2,2,1,1,1,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],63),([7,2,2,1,1],-63),([7,2,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8170,node7488x8170,node5440x8170,by simp⟩

theorem node5184x8170 : directEndpoint [7,4,2] [2,2,2,1,1,1,1,1,1,1] = (84 : ℤ) := by
  decide +kernel

theorem node29760x32682 : directEndpoint [7,4,2,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-237 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1],-90),([7,2,2,1,1],-63),([7,4,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7440x8170,node7488x8170,node5184x8170,by simp⟩

theorem node7232x8170 : directEndpoint [7,4,1,1] [2,2,2,1,1,1,1,1,1,1] = (-16 : ℤ) := by
  decide +kernel

theorem node21568x32682 : directEndpoint [7,4,2,2] [2,2,2,2,1,1,1,1,1,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([5,4,2,2],12),([7,2,2,2],0),([7,4,1,1],-16),([7,4,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5392x8170,node5440x8170,node7232x8170,node5184x8170,by simp⟩

theorem node87104x130730 : directEndpoint [7,4,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (640 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],165),([7,2,2,2,2],126),([7,4,2,1,1],-237),([7,4,2,2],112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x32682,node21824x32682,node29760x32682,node21568x32682,by simp⟩

theorem node25664x32682 : directEndpoint [7,4,3,1] [2,2,2,2,1,1,1,1,1,1,1] = (-9 : ℤ) := by
  decide +kernel

theorem node74816x130730 : directEndpoint [7,4,3,3] [2,2,2,2,2,1,1,1,1,1,1,1] = (-126 : ℤ) := by
  refine certified_endpoint [([5,4,3,3],-5),([7,4,2,2],112),([7,4,3,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18704x32682,node21568x32682,node25664x32682,by simp⟩

theorem node336960x522922 : directEndpoint [7,4,3,3,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-936 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2],-170),([7,4,2,2,2],640),([7,4,3,3],-126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84240x130730,node87104x130730,node74816x130730,by simp⟩

theorem node7744x8170 : directEndpoint [7,3,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-120 : ℤ) := by
  decide +kernel

theorem node4672x8170 : directEndpoint [7,3,3] [2,2,2,1,1,1,1,1,1,1] = (45 : ℤ) := by
  decide +kernel

theorem node29248x32682 : directEndpoint [7,3,3,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-102 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],0),([7,2,2,1,1],-63),([7,3,1,1,1],-120),([7,3,3],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8170,node7488x8170,node7744x8170,node4672x8170,by simp⟩

theorem node21056x32682 : directEndpoint [7,3,3,2] [2,2,2,2,1,1,1,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([5,3,3,2],45),([7,2,2,2],0),([7,3,3],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5264x8170,node5440x8170,node4672x8170,by simp⟩

theorem node86592x130730 : directEndpoint [7,3,3,2,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (24 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],-42),([7,2,2,2,2],126),([7,3,3,1,1],-102),([7,3,3,2],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x32682,node21824x32682,node29248x32682,node21056x32682,by simp⟩

theorem node17472x32682 : directEndpoint [7,4,4] [2,2,2,2,1,1,1,1,1,1,1] = (57 : ℤ) := by
  decide +kernel

theorem node115776x130730 : directEndpoint [7,4,4,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-300 : ℤ) := by
  refine certified_endpoint [([5,4,4,1,1],-108),([7,3,3,1,1],-102),([7,4,2,1,1],-237),([7,4,4],57)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node28944x32682,node29248x32682,node29760x32682,node17472x32682,by simp⟩

theorem node83008x130730 : directEndpoint [7,4,4,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (64 : ℤ) := by
  refine certified_endpoint [([5,4,4,2],-15),([7,3,3,2],90),([7,4,2,2],112),([7,4,4],57)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node20752x32682,node21056x32682,node21568x32682,node17472x32682,by simp⟩

theorem node345152x522922 : directEndpoint [7,4,4,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (1280 : ℤ) := by
  refine certified_endpoint [([5,4,4,2,2],300),([7,3,3,2,2],24),([7,4,2,2,2],640),([7,4,4,1,1],-300),([7,4,4,2],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86288x130730,node86592x130730,node87104x130730,node115776x130730,node83008x130730,by simp⟩

theorem node279616x522922 : directEndpoint [7,4,4,4] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([5,4,4,4],-10),([7,4,3,3],-126),([7,4,4,2],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node69904x130730,node74816x130730,node83008x130730,by simp⟩

theorem node1328192x2091690 : directEndpoint [7,4,4,4,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (2856 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2],460),([7,4,3,3,2],-936),([7,4,4,2,2],1280),([7,4,4,4],180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node332048x522922,node336960x522922,node345152x522922,node279616x522922,by simp⟩

theorem node20544x32682 : directEndpoint [7,6,2] [2,2,2,2,1,1,1,1,1,1,1] = (113 : ℤ) := by
  decide +kernel

theorem node118848x130730 : directEndpoint [7,6,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-350 : ℤ) := by
  refine certified_endpoint [([7,4,2,1,1],-237),([7,6,2],113)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29760x32682,node20544x32682,by simp⟩

theorem node28736x32682 : directEndpoint [7,6,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem node86080x130730 : directEndpoint [7,6,2,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (270 : ℤ) := by
  refine certified_endpoint [([7,4,2,2],112),([7,6,1,1],-45),([7,6,2],113)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21568x32682,node28736x32682,node20544x32682,by simp⟩

theorem node348224x522922 : directEndpoint [7,6,2,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (1260 : ℤ) := by
  refine certified_endpoint [([7,4,2,2,2],640),([7,6,2,1,1],-350),([7,6,2,2],270)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87104x130730,node118848x130730,node86080x130730,by simp⟩

theorem node102464x130730 : directEndpoint [7,6,3,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-54 : ℤ) := by
  decide +kernel

theorem node299072x522922 : directEndpoint [7,6,3,3] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-450 : ℤ) := by
  refine certified_endpoint [([7,4,3,3],-126),([7,6,2,2],270),([7,6,3,1],-54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node74816x130730,node86080x130730,node102464x130730,by simp⟩

theorem node1347648x2091690 : directEndpoint [7,6,3,3,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-2646 : ℤ) := by
  refine certified_endpoint [([7,4,3,3,2],-936),([7,6,2,2,2],1260),([7,6,3,3],-450)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336960x522922,node348224x522922,node299072x522922,by simp⟩

theorem node69696x130730 : directEndpoint [7,6,4] [2,2,2,2,2,1,1,1,1,1,1,1] = (170 : ℤ) := by
  refine certified_endpoint [([7,4,4],57),([7,6,2],113)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node17472x32682,node20544x32682,by simp⟩

theorem node462912x522922 : directEndpoint [7,6,4,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-820 : ℤ) := by
  refine certified_endpoint [([7,4,4,1,1],-300),([7,6,2,1,1],-350),([7,6,4],170)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node115776x130730,node118848x130730,node69696x130730,by simp⟩

theorem node331840x522922 : directEndpoint [7,6,4,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (504 : ℤ) := by
  refine certified_endpoint [([7,4,4,2],64),([7,6,2,2],270),([7,6,4],170)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node83008x130730,node86080x130730,node69696x130730,by simp⟩

theorem node1380416x2091690 : directEndpoint [7,6,4,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (3864 : ℤ) := by
  refine certified_endpoint [([7,4,4,2,2],1280),([7,6,2,2,2],1260),([7,6,4,1,1],-820),([7,6,4,2],504)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node345152x522922,node348224x522922,node462912x522922,node331840x522922,by simp⟩

theorem node1118272x2091690 : directEndpoint [7,6,4,4] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (1134 : ℤ) := by
  refine certified_endpoint [([7,4,4,4],180),([7,6,3,3],-450),([7,6,4,2],504)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node279616x522922,node299072x522922,node331840x522922,by simp⟩

theorem node5312576x8366762 : directEndpoint [7,6,4,4,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (10500 : ℤ) := by
  refine certified_endpoint [([7,4,4,4,2],2856),([7,6,3,3,2],-2646),([7,6,4,2,2],3864),([7,6,4,4],1134)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1328192x2091690,node1347648x2091690,node1380416x2091690,node1118272x2091690,by simp⟩

theorem node55644224x66934100 : directEndpoint [7,6,4,4,2,2,1] [3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-21000 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,2,1],10500),([7,6,3,2,2,2,1],0),([7,6,4,4,2],10500)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6955536x8366762,node6983744x8366762,node5312576x8366762,by simp⟩

theorem pass66934100 : sourceCheck [3,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x66934100]
  decide +kernel

#print axioms pass66934100
end
end KiwiLean.S0047.FiniteAtlas26
