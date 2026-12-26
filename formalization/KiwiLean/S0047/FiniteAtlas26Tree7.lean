import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas26Data
import KiwiLean.S0047.FiniteAtlas26Tree6

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas26
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node6826x7850 : directEndpoint [2,2,2,2,2,2,1] [2,2,2,2,2,1,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem node1962x1962 : directEndpoint [2,2,2,2,1,1,1] [2,2,2,2,1,1,1] = (5 : ℤ) := by
  decide +kernel

theorem node2020x1962 : directEndpoint [3,3,1,1,1,1,1] [2,2,2,2,1,1,1] = (9 : ℤ) := by
  decide +kernel

theorem node1700x1962 : directEndpoint [3,3,2,2,1] [2,2,2,2,1,1,1] = (6 : ℤ) := by
  decide +kernel

theorem node7844x7850 : directEndpoint [3,3,2,2,1,1,1] [2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1],5),([3,3,1,1,1,1,1],9),([3,3,2,2,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1962x1962,node2020x1962,node1700x1962,by simp⟩

theorem node27300x31402 : directEndpoint [3,3,2,2,2,2,1] [2,2,2,2,2,2,1,1,1] = (25 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1],-5),([3,3,2,2,1,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6826x7850,node7844x7850,by simp⟩

theorem node2004x1962 : directEndpoint [3,2,2,1,1,1,1] [2,2,2,2,1,1,1] = (-2 : ℤ) := by
  decide +kernel

theorem node1828x1962 : directEndpoint [3,3,3,1,1] [2,2,2,2,1,1,1] = (-4 : ℤ) := by
  decide +kernel

theorem node7972x7850 : directEndpoint [3,3,3,1,1,1,1] [2,2,2,2,2,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],-2),([3,3,1,1,1,1,1],9),([3,3,3,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x1962,node2020x1962,node1828x1962,by simp⟩

theorem node6436x7850 : directEndpoint [3,3,3,3,1] [2,2,2,2,2,1,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem node31012x31402 : directEndpoint [3,3,3,3,1,1,1] [2,2,2,2,2,2,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1],-20),([3,3,3,1,1,1,1],15),([3,3,3,3,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7844x7850,node7972x7850,node6436x7850,by simp⟩

theorem node108836x125610 : directEndpoint [3,3,3,3,2,2,1] [2,2,2,2,2,2,2,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1],25),([3,3,3,3,1,1,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27300x31402,node31012x31402,by simp⟩

theorem node2024x1962 : directEndpoint [4,2,1,1,1,1,1] [2,2,2,2,1,1,1] = (-6 : ℤ) := by
  decide +kernel

theorem node1704x1962 : directEndpoint [4,2,2,2,1] [2,2,2,2,1,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem node7848x7850 : directEndpoint [4,2,2,2,1,1,1] [2,2,2,2,2,1,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1],5),([4,2,1,1,1,1,1],-6),([4,2,2,2,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1962x1962,node2024x1962,node1704x1962,by simp⟩

theorem node27304x31402 : directEndpoint [4,2,2,2,2,2,1] [2,2,2,2,2,2,1,1,1] = (-21 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1],-5),([4,2,2,2,1,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6826x7850,node7848x7850,by simp⟩

theorem node1928x1962 : directEndpoint [4,4,1,1,1] [2,2,2,2,1,1,1] = (9 : ℤ) := by
  decide +kernel

theorem node8072x7850 : directEndpoint [4,4,1,1,1,1,1] [2,2,2,2,2,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],9),([4,2,1,1,1,1,1],-6),([4,4,1,1,1],9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x1962,node2024x1962,node1928x1962,by simp⟩

theorem node6792x7850 : directEndpoint [4,4,2,2,1] [2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem node31368x31402 : directEndpoint [4,4,2,2,1,1,1] [2,2,2,2,2,2,1,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1],-20),([4,2,2,2,1,1,1],16),([4,4,1,1,1,1,1],-24),([4,4,2,2,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7844x7850,node7848x7850,node8072x7850,node6792x7850,by simp⟩

theorem node109192x125610 : directEndpoint [4,4,2,2,2,2,1] [2,2,2,2,2,2,2,1,1,1] = (-126 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1],25),([4,2,2,2,2,2,1],-21),([4,4,2,2,1,1,1],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27300x31402,node27304x31402,node31368x31402,by simp⟩

theorem node7304x7850 : directEndpoint [4,4,3,1,1] [2,2,2,2,2,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node31880x31402 : directEndpoint [4,4,3,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (-54 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],15),([4,4,1,1,1,1,1],-24),([4,4,3,1,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x7850,node8072x7850,node7304x7850,by simp⟩

theorem node25736x31402 : directEndpoint [4,4,3,3,1] [2,2,2,2,2,2,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1],-10),([4,4,2,2,1],-20),([4,4,3,1,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6436x7850,node6792x7850,node7304x7850,by simp⟩

theorem node124040x125610 : directEndpoint [4,4,3,3,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (-224 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1],45),([4,4,2,2,1,1,1],80),([4,4,3,1,1,1,1],-54),([4,4,3,3,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31012x31402,node31368x31402,node31880x31402,node25736x31402,by simp⟩

theorem node435336x502442 : directEndpoint [4,4,3,3,2,2,1] [2,2,2,2,2,2,2,2,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1],-70),([4,4,2,2,2,2,1],-126),([4,4,3,3,1,1,1],-224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108836x125610,node109192x125610,node124040x125610,by simp⟩

theorem node6728x7850 : directEndpoint [4,3,3,2,1] [2,2,2,2,2,1,1,1] = (5 : ℤ) := by
  decide +kernel

theorem node31304x31402 : directEndpoint [4,3,3,2,1,1,1] [2,2,2,2,2,2,1,1,1] = (-21 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,1,1,1],16),([4,3,3,2,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7848x7850,node6728x7850,by simp⟩

theorem node109128x125610 : directEndpoint [4,3,3,2,2,2,1] [2,2,2,2,2,2,2,1,1,1] = (42 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1],-21),([4,3,3,2,1,1,1],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27304x31402,node31304x31402,by simp⟩

theorem node26760x31402 : directEndpoint [4,4,4,2,1] [2,2,2,2,2,2,1,1,1] = (-25 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,1],5),([4,4,2,2,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6728x7850,node6792x7850,by simp⟩

theorem node125064x125610 : directEndpoint [4,4,4,2,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,1,1,1],-21),([4,4,2,2,1,1,1],80),([4,4,4,2,1],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31304x31402,node31368x31402,node26760x31402,by simp⟩

theorem node436360x502442 : directEndpoint [4,4,4,2,2,2,1] [2,2,2,2,2,2,2,2,1,1,1] = (-294 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],42),([4,4,2,2,2,2,1],-126),([4,4,4,2,1,1,1],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x125610,node109192x125610,node125064x125610,by simp⟩

theorem node100488x125610 : directEndpoint [4,4,4,4,1] [2,2,2,2,2,2,2,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1],45),([4,4,4,2,1],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25736x31402,node26760x31402,by simp⟩

theorem node493704x502442 : directEndpoint [4,4,4,4,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1,1,1],-224),([4,4,4,2,1,1,1],126),([4,4,4,4,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124040x125610,node125064x125610,node100488x125610,by simp⟩

theorem node1738888x2009770 : directEndpoint [4,4,4,4,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (-1134 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,2,1],420),([4,4,4,2,2,2,1],-294),([4,4,4,4,1,1,1],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435336x502442,node436360x502442,node493704x502442,by simp⟩

theorem node2032x1962 : directEndpoint [5,1,1,1,1,1,1] [2,2,2,2,1,1,1] = (2 : ℤ) := by
  decide +kernel

theorem node1936x1962 : directEndpoint [5,3,1,1,1] [2,2,2,2,1,1,1] = (-4 : ℤ) := by
  decide +kernel

theorem node8080x7850 : directEndpoint [5,3,1,1,1,1,1] [2,2,2,2,2,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],9),([5,1,1,1,1,1,1],2),([5,3,1,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x1962,node2032x1962,node1936x1962,by simp⟩

theorem node6800x7850 : directEndpoint [5,3,2,2,1] [2,2,2,2,2,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem node31376x31402 : directEndpoint [5,3,2,2,1,1,1] [2,2,2,2,2,2,1,1,1] = (-45 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1],-20),([5,3,1,1,1,1,1],15),([5,3,2,2,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7844x7850,node8080x7850,node6800x7850,by simp⟩

theorem node109200x125610 : directEndpoint [5,3,2,2,2,2,1] [2,2,2,2,2,2,2,1,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1],25),([5,3,2,2,1,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27300x31402,node31376x31402,by simp⟩

theorem node1872x1962 : directEndpoint [5,2,2,1,1] [2,2,2,2,1,1,1] = (-4 : ℤ) := by
  decide +kernel

theorem node8016x7850 : directEndpoint [5,2,2,1,1,1,1] [2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],-2),([5,1,1,1,1,1,1],2),([5,2,2,1,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x1962,node2032x1962,node1872x1962,by simp⟩

theorem node7312x7850 : directEndpoint [5,3,3,1,1] [2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node31888x31402 : directEndpoint [5,3,3,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],15),([5,2,2,1,1,1,1],0),([5,3,1,1,1,1,1],15),([5,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x7850,node8016x7850,node8080x7850,node7312x7850,by simp⟩

theorem node25744x31402 : directEndpoint [5,3,3,3,1] [2,2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1],-10),([5,3,2,2,1],10),([5,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6436x7850,node6800x7850,node7312x7850,by simp⟩

theorem node124048x125610 : directEndpoint [5,3,3,3,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1],45),([5,3,2,2,1,1,1],-45),([5,3,3,1,1,1,1],30),([5,3,3,3,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31012x31402,node31376x31402,node31888x31402,node25744x31402,by simp⟩

theorem node435344x502442 : directEndpoint [5,3,3,3,2,2,1] [2,2,2,2,2,2,2,2,1,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1],-70),([5,3,2,2,2,2,1],70),([5,3,3,3,1,1,1],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108836x125610,node109200x125610,node124048x125610,by simp⟩

theorem node7696x7850 : directEndpoint [5,5,1,1,1] [2,2,2,2,2,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node32272x31402 : directEndpoint [5,5,1,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (54 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1],-24),([5,3,1,1,1,1,1],15),([5,5,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8072x7850,node8080x7850,node7696x7850,by simp⟩

theorem node27152x31402 : directEndpoint [5,5,2,2,1] [2,2,2,2,2,2,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1],-20),([5,3,2,2,1],10),([5,5,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6792x7850,node6800x7850,node7696x7850,by simp⟩

theorem node125456x125610 : directEndpoint [5,5,2,2,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (-224 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1,1],80),([5,3,2,2,1,1,1],-45),([5,5,1,1,1,1,1],54),([5,5,2,2,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31368x31402,node31376x31402,node32272x31402,node27152x31402,by simp⟩

theorem node436752x502442 : directEndpoint [5,5,2,2,2,2,1] [2,2,2,2,2,2,2,2,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1],-126),([5,3,2,2,2,2,1],70),([5,5,2,2,1,1,1],-224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109192x125610,node109200x125610,node125456x125610,by simp⟩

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

theorem node102928x125610 : directEndpoint [5,5,3,3,1] [2,2,2,2,2,2,2,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1],45),([5,3,3,3,1],-20),([5,5,2,2,1],45),([5,5,3,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25736x31402,node25744x31402,node27152x31402,node29200x31402,by simp⟩

theorem node496144x502442 : directEndpoint [5,5,3,3,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (896 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1,1,1],-224),([5,3,3,3,1,1,1],140),([5,5,2,2,1,1,1],-224),([5,5,3,1,1,1,1],168),([5,5,3,3,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124040x125610,node124048x125610,node125456x125610,node127504x125610,node102928x125610,by simp⟩

theorem node1741328x2009770 : directEndpoint [5,5,3,3,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (-2016 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,2,1],420),([5,3,3,3,2,2,1],-280),([5,5,2,2,2,2,1],420),([5,5,3,3,1,1,1],896)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435336x502442,node435344x502442,node436752x502442,node496144x502442,by simp⟩

theorem node107024x125610 : directEndpoint [5,5,4,2,1] [2,2,2,2,2,2,2,1,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,1],-25),([5,5,2,2,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node26760x31402,node27152x31402,by simp⟩

theorem node500240x502442 : directEndpoint [5,5,4,2,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-420 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,1,1,1],126),([5,5,2,2,1,1,1],-224),([5,5,4,2,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node125064x125610,node125456x125610,node107024x125610,by simp⟩

theorem node1745424x2009770 : directEndpoint [5,5,4,2,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (1134 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,2,2,1],-294),([5,5,2,2,2,2,1],420),([5,5,4,2,1,1,1],-420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node436360x502442,node436752x502442,node500240x502442,by simp⟩

theorem node401936x502442 : directEndpoint [5,5,4,4,1] [2,2,2,2,2,2,2,2,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,1],-70),([5,5,3,3,1],-140),([5,5,4,2,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node100488x125610,node102928x125610,node107024x125610,by simp⟩

theorem node1974800x2009770 : directEndpoint [5,5,4,4,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (-2016 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,1,1,1],420),([5,5,3,3,1,1,1],896),([5,5,4,2,1,1,1],-420),([5,5,4,4,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node493704x502442,node496144x502442,node500240x502442,node401936x502442,by simp⟩

theorem node6955536x8039082 : directEndpoint [5,5,4,4,2,2,1] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (6300 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2,2,1],-1134),([5,5,3,3,2,2,1],-2016),([5,5,4,2,2,2,1],1134),([5,5,4,4,1,1,1],-2016)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1738888x2009770,node1741328x2009770,node1745424x2009770,node1974800x2009770,by simp⟩

theorem node1745984x2009770 : directEndpoint [7,4,3,2,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node2003008x2009770 : directEndpoint [7,6,3,2,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node6983744x8039082 : directEndpoint [7,6,3,2,2,2,1] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([7,4,3,2,2,2,1],0),([7,6,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1745984x2009770,node2003008x2009770,by simp⟩

theorem node5456x7850 : directEndpoint [5,2,2,2,2] [2,2,2,2,2,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node7440x7850 : directEndpoint [5,4,2,1,1] [2,2,2,2,2,1,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem node5392x7850 : directEndpoint [5,4,2,2] [2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem node21776x31402 : directEndpoint [5,4,2,2,2] [2,2,2,2,2,2,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],15),([5,4,2,1,1],-10),([5,4,2,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x7850,node7440x7850,node5392x7850,by simp⟩

theorem node18704x31402 : directEndpoint [5,4,3,3] [2,2,2,2,2,2,1,1,1] = (-25 : ℤ) := by
  decide +kernel

theorem node84240x125610 : directEndpoint [5,4,3,3,2] [2,2,2,2,2,2,2,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],45),([5,4,3,3],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x31402,node18704x31402,by simp⟩

theorem node5412x7850 : directEndpoint [3,3,3,2,2] [2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node5264x7850 : directEndpoint [5,3,3,2] [2,2,2,2,2,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node21648x31402 : directEndpoint [5,3,3,2,2] [2,2,2,2,2,2,1,1,1] = (-30 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],0),([5,2,2,2,2],15),([5,3,3,1,1],0),([5,3,3,2],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x7850,node5456x7850,node7312x7850,node5264x7850,by simp⟩

theorem node4368x7850 : directEndpoint [5,4,4] [2,2,2,2,2,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem node28944x31402 : directEndpoint [5,4,4,1,1] [2,2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],0),([5,4,2,1,1],-10),([5,4,4],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x7850,node7440x7850,node4368x7850,by simp⟩

theorem node20752x31402 : directEndpoint [5,4,4,2] [2,2,2,2,2,2,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([5,3,3,2],-15),([5,4,2,2],20),([5,4,4],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5264x7850,node5392x7850,node4368x7850,by simp⟩

theorem node86288x125610 : directEndpoint [5,4,4,2,2] [2,2,2,2,2,2,2,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],-30),([5,4,2,2,2],45),([5,4,4,1,1],-20),([5,4,4,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x31402,node21776x31402,node28944x31402,node20752x31402,by simp⟩

theorem node69904x125610 : directEndpoint [5,4,4,4] [2,2,2,2,2,2,2,1,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([5,4,3,3],-25),([5,4,4,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18704x31402,node20752x31402,by simp⟩

theorem node332048x502442 : directEndpoint [5,4,4,4,2] [2,2,2,2,2,2,2,2,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2],-70),([5,4,4,2,2],140),([5,4,4,4],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84240x125610,node86288x125610,node69904x125610,by simp⟩

theorem node7488x7850 : directEndpoint [7,2,2,1,1] [2,2,2,2,2,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node5440x7850 : directEndpoint [7,2,2,2] [2,2,2,2,2,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem node21824x31402 : directEndpoint [7,2,2,2,2] [2,2,2,2,2,2,1,1,1] = (54 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],15),([7,2,2,1,1],-15),([7,2,2,2],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x7850,node7488x7850,node5440x7850,by simp⟩

theorem node5184x7850 : directEndpoint [7,4,2] [2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem node29760x31402 : directEndpoint [7,4,2,1,1] [2,2,2,2,2,2,1,1,1] = (-45 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1],-10),([7,2,2,1,1],-15),([7,4,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7440x7850,node7488x7850,node5184x7850,by simp⟩

theorem node7232x7850 : directEndpoint [7,4,1,1] [2,2,2,2,2,1,1,1] = (-16 : ℤ) := by
  decide +kernel

theorem node21568x31402 : directEndpoint [7,4,2,2] [2,2,2,2,2,2,1,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([5,4,2,2],20),([7,2,2,2],24),([7,4,1,1],-16),([7,4,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5392x7850,node5440x7850,node7232x7850,node5184x7850,by simp⟩

theorem node87104x125610 : directEndpoint [7,4,2,2,2] [2,2,2,2,2,2,2,1,1,1] = (224 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],45),([7,2,2,2,2],54),([7,4,2,1,1],-45),([7,4,2,2],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x31402,node21824x31402,node29760x31402,node21568x31402,by simp⟩

theorem node25664x31402 : directEndpoint [7,4,3,1] [2,2,2,2,2,2,1,1,1] = (-21 : ℤ) := by
  decide +kernel

theorem node74816x125610 : directEndpoint [7,4,3,3] [2,2,2,2,2,2,2,1,1,1] = (-126 : ℤ) := by
  refine certified_endpoint [([5,4,3,3],-25),([7,4,2,2],80),([7,4,3,1],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18704x31402,node21568x31402,node25664x31402,by simp⟩

theorem node336960x502442 : directEndpoint [7,4,3,3,2] [2,2,2,2,2,2,2,2,1,1,1] = (-420 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2],-70),([7,4,2,2,2],224),([7,4,3,3],-126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84240x125610,node87104x125610,node74816x125610,by simp⟩

theorem node7744x7850 : directEndpoint [7,3,1,1,1] [2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node4672x7850 : directEndpoint [7,3,3] [2,2,2,2,2,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node29248x31402 : directEndpoint [7,3,3,1,1] [2,2,2,2,2,2,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],0),([7,2,2,1,1],-15),([7,3,1,1,1],0),([7,3,3],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x7850,node7488x7850,node7744x7850,node4672x7850,by simp⟩

theorem node21056x31402 : directEndpoint [7,3,3,2] [2,2,2,2,2,2,1,1,1] = (-54 : ℤ) := by
  refine certified_endpoint [([5,3,3,2],-15),([7,2,2,2],24),([7,3,3],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5264x7850,node5440x7850,node4672x7850,by simp⟩

theorem node86592x125610 : directEndpoint [7,3,3,2,2] [2,2,2,2,2,2,2,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],-30),([7,2,2,2,2],54),([7,3,3,1,1],30),([7,3,3,2],-54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x31402,node21824x31402,node29248x31402,node21056x31402,by simp⟩

theorem node17472x31402 : directEndpoint [7,4,4] [2,2,2,2,2,2,1,1,1] = (45 : ℤ) := by
  decide +kernel

theorem node115776x125610 : directEndpoint [7,4,4,1,1] [2,2,2,2,2,2,2,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([5,4,4,1,1],-20),([7,3,3,1,1],30),([7,4,2,1,1],-45),([7,4,4],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node28944x31402,node29248x31402,node29760x31402,node17472x31402,by simp⟩

theorem node83008x125610 : directEndpoint [7,4,4,2] [2,2,2,2,2,2,2,1,1,1] = (224 : ℤ) := by
  refine certified_endpoint [([5,4,4,2],45),([7,3,3,2],-54),([7,4,2,2],80),([7,4,4],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node20752x31402,node21056x31402,node21568x31402,node17472x31402,by simp⟩

theorem node345152x502442 : directEndpoint [7,4,4,2,2] [2,2,2,2,2,2,2,2,1,1,1] = (896 : ℤ) := by
  refine certified_endpoint [([5,4,4,2,2],140),([7,3,3,2,2],-168),([7,4,2,2,2],224),([7,4,4,1,1],-140),([7,4,4,2],224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86288x125610,node86592x125610,node87104x125610,node115776x125610,node83008x125610,by simp⟩

theorem node279616x502442 : directEndpoint [7,4,4,4] [2,2,2,2,2,2,2,2,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([5,4,4,4],70),([7,4,3,3],-126),([7,4,4,2],224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node69904x125610,node74816x125610,node83008x125610,by simp⟩

theorem node1328192x2009770 : directEndpoint [7,4,4,4,2] [2,2,2,2,2,2,2,2,2,1,1,1] = (2016 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2],280),([7,4,3,3,2],-420),([7,4,4,2,2],896),([7,4,4,4],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node332048x502442,node336960x502442,node345152x502442,node279616x502442,by simp⟩

theorem node20544x31402 : directEndpoint [7,6,2] [2,2,2,2,2,2,1,1,1] = (25 : ℤ) := by
  decide +kernel

theorem node118848x125610 : directEndpoint [7,6,2,1,1] [2,2,2,2,2,2,2,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([7,4,2,1,1],-45),([7,6,2],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29760x31402,node20544x31402,by simp⟩

theorem node28736x31402 : directEndpoint [7,6,1,1] [2,2,2,2,2,2,1,1,1] = (-21 : ℤ) := by
  decide +kernel

theorem node86080x125610 : directEndpoint [7,6,2,2] [2,2,2,2,2,2,2,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([7,4,2,2],80),([7,6,1,1],-21),([7,6,2],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21568x31402,node28736x31402,node20544x31402,by simp⟩

theorem node348224x502442 : directEndpoint [7,6,2,2,2] [2,2,2,2,2,2,2,2,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([7,4,2,2,2],224),([7,6,2,1,1],-70),([7,6,2,2],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87104x125610,node118848x125610,node86080x125610,by simp⟩

theorem node102464x125610 : directEndpoint [7,6,3,1] [2,2,2,2,2,2,2,1,1,1] = (-42 : ℤ) := by
  decide +kernel

theorem node299072x502442 : directEndpoint [7,6,3,3] [2,2,2,2,2,2,2,2,1,1,1] = (-294 : ℤ) := by
  refine certified_endpoint [([7,4,3,3],-126),([7,6,2,2],126),([7,6,3,1],-42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node74816x125610,node86080x125610,node102464x125610,by simp⟩

theorem node1347648x2009770 : directEndpoint [7,6,3,3,2] [2,2,2,2,2,2,2,2,2,1,1,1] = (-1134 : ℤ) := by
  refine certified_endpoint [([7,4,3,3,2],-420),([7,6,2,2,2],420),([7,6,3,3],-294)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336960x502442,node348224x502442,node299072x502442,by simp⟩

theorem node69696x125610 : directEndpoint [7,6,4] [2,2,2,2,2,2,2,1,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([7,4,4],45),([7,6,2],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node17472x31402,node20544x31402,by simp⟩

theorem node462912x502442 : directEndpoint [7,6,4,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([7,4,4,1,1],-140),([7,6,2,1,1],-70),([7,6,4],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node115776x125610,node118848x125610,node69696x125610,by simp⟩

theorem node331840x502442 : directEndpoint [7,6,4,2] [2,2,2,2,2,2,2,2,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([7,4,4,2],224),([7,6,2,2],126),([7,6,4],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node83008x125610,node86080x125610,node69696x125610,by simp⟩

theorem node1380416x2009770 : directEndpoint [7,6,4,2,2] [2,2,2,2,2,2,2,2,2,1,1,1] = (2016 : ℤ) := by
  refine certified_endpoint [([7,4,4,2,2],896),([7,6,2,2,2],420),([7,6,4,1,1],-280),([7,6,4,2],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node345152x502442,node348224x502442,node462912x502442,node331840x502442,by simp⟩

theorem node1118272x2009770 : directEndpoint [7,6,4,4] [2,2,2,2,2,2,2,2,2,1,1,1] = (1134 : ℤ) := by
  refine certified_endpoint [([7,4,4,4],420),([7,6,3,3],-294),([7,6,4,2],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node279616x502442,node299072x502442,node331840x502442,by simp⟩

theorem node5312576x8039082 : directEndpoint [7,6,4,4,2] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (6300 : ℤ) := by
  refine certified_endpoint [([7,4,4,4,2],2016),([7,6,3,3,2],-1134),([7,6,4,2,2],2016),([7,6,4,4],1134)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1328192x2009770,node1347648x2009770,node1380416x2009770,node1118272x2009770,by simp⟩

theorem node55644224x64312660 : directEndpoint [7,6,4,4,2,2,1] [3,2,2,2,2,2,2,2,2,2,2,1,1,1] = (-12600 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,2,1],6300),([7,6,3,2,2,2,1],0),([7,6,4,4,2],6300)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6955536x8039082,node6983744x8039082,node5312576x8039082,by simp⟩

theorem pass64312660 : sourceCheck [3,2,2,2,2,2,2,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x64312660]
  decide +kernel

#print axioms pass64312660
end
end KiwiLean.S0047.FiniteAtlas26
