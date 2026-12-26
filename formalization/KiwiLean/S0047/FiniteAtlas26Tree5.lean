import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas26Data
import KiwiLean.S0047.FiniteAtlas26Tree4

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas26
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node27300x32762 : directEndpoint [3,3,2,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (1705 : ℤ) := by
  decide +kernel

theorem node7844x8190 : directEndpoint [3,3,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-1540 : ℤ) := by
  decide +kernel

theorem node7972x8190 : directEndpoint [3,3,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-825 : ℤ) := by
  decide +kernel

theorem node6436x8190 : directEndpoint [3,3,3,3,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-330 : ℤ) := by
  decide +kernel

theorem node31012x32762 : directEndpoint [3,3,3,3,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (1045 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1],-1540),([3,3,3,1,1,1,1],-825),([3,3,3,3,1],-330)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7844x8190,node7972x8190,node6436x8190,by simp⟩

theorem node108836x131050 : directEndpoint [3,3,3,3,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-2750 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1],1705),([3,3,3,3,1,1,1],1045)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27300x32762,node31012x32762,by simp⟩

theorem node27304x32762 : directEndpoint [4,2,2,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (1419 : ℤ) := by
  decide +kernel

theorem node7848x8190 : directEndpoint [4,2,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-1584 : ℤ) := by
  decide +kernel

theorem node8072x8190 : directEndpoint [4,4,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-616 : ℤ) := by
  decide +kernel

theorem node6792x8190 : directEndpoint [4,4,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-660 : ℤ) := by
  decide +kernel

theorem node31368x32762 : directEndpoint [4,4,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1],-1540),([4,2,2,2,1,1,1],-1584),([4,4,1,1,1,1,1],-616),([4,4,2,2,1],-660)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7844x8190,node7848x8190,node8072x8190,node6792x8190,by simp⟩

theorem node109192x131050 : directEndpoint [4,4,2,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1518 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1],1705),([4,2,2,2,2,2,1],1419),([4,4,2,2,1,1,1],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27300x32762,node27304x32762,node31368x32762,by simp⟩

theorem node7304x8190 : directEndpoint [4,4,3,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-297 : ℤ) := by
  decide +kernel

theorem node31880x32762 : directEndpoint [4,4,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (506 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],-825),([4,4,1,1,1,1,1],-616),([4,4,3,1,1],-297)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x8190,node8072x8190,node7304x8190,by simp⟩

theorem node25736x32762 : directEndpoint [4,4,3,3,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (693 : ℤ) := by
  decide +kernel

theorem node124040x131050 : directEndpoint [4,4,3,3,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-2464 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1],1045),([4,4,2,2,1,1,1],1232),([4,4,3,1,1,1,1],506),([4,4,3,3,1],693)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31012x32762,node31368x32762,node31880x32762,node25736x32762,by simp⟩

theorem node435336x524202 : directEndpoint [4,4,3,3,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (6732 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1],-2750),([4,4,2,2,2,2,1],-1518),([4,4,3,3,1,1,1],-2464)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108836x131050,node109192x131050,node124040x131050,by simp⟩

theorem node31304x32762 : directEndpoint [4,3,3,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (2739 : ℤ) := by
  decide +kernel

theorem node109128x131050 : directEndpoint [4,3,3,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-4158 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1],1419),([4,3,3,2,1,1,1],2739)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27304x32762,node31304x32762,by simp⟩

theorem node26760x32762 : directEndpoint [4,4,4,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (495 : ℤ) := by
  decide +kernel

theorem node125064x131050 : directEndpoint [4,4,4,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-2002 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,1,1,1],2739),([4,4,2,2,1,1,1],1232),([4,4,4,2,1],495)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31304x32762,node31368x32762,node26760x32762,by simp⟩

theorem node436360x524202 : directEndpoint [4,4,4,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (4642 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],-4158),([4,4,2,2,2,2,1],-1518),([4,4,4,2,1,1,1],-2002)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x131050,node109192x131050,node125064x131050,by simp⟩

theorem node100488x131050 : directEndpoint [4,4,4,4,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-198 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1],693),([4,4,4,2,1],495)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25736x32762,node26760x32762,by simp⟩

theorem node493704x524202 : directEndpoint [4,4,4,4,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (660 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1,1,1],-2464),([4,4,4,2,1,1,1],-2002),([4,4,4,4,1],-198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124040x131050,node125064x131050,node100488x131050,by simp⟩

theorem node1738888x2096810 : directEndpoint [4,4,4,4,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-2750 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,2,1],6732),([4,4,4,2,2,2,1],4642),([4,4,4,4,1,1,1],660)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435336x524202,node436360x524202,node493704x524202,by simp⟩

theorem node8080x8190 : directEndpoint [5,3,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-945 : ℤ) := by
  decide +kernel

theorem node6800x8190 : directEndpoint [5,3,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-550 : ℤ) := by
  decide +kernel

theorem node31376x32762 : directEndpoint [5,3,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-45 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1],-1540),([5,3,1,1,1,1,1],-945),([5,3,2,2,1],-550)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7844x8190,node8080x8190,node6800x8190,by simp⟩

theorem node109200x131050 : directEndpoint [5,3,2,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (1750 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1],1705),([5,3,2,2,1,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27300x32762,node31376x32762,by simp⟩

theorem node8016x8190 : directEndpoint [5,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (-1200 : ℤ) := by
  decide +kernel

theorem node7312x8190 : directEndpoint [5,3,3,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node31888x32762 : directEndpoint [5,3,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-570 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],-825),([5,2,2,1,1,1,1],-1200),([5,3,1,1,1,1,1],-945),([5,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x8190,node8016x8190,node8080x8190,node7312x8190,by simp⟩

theorem node25744x32762 : directEndpoint [5,3,3,3,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (220 : ℤ) := by
  decide +kernel

theorem node124048x131050 : directEndpoint [5,3,3,3,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (300 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1],1045),([5,3,2,2,1,1,1],-45),([5,3,3,1,1,1,1],-570),([5,3,3,3,1],220)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31012x32762,node31376x32762,node31888x32762,node25744x32762,by simp⟩

theorem node435344x524202 : directEndpoint [5,3,3,3,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-4800 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1],-2750),([5,3,2,2,2,2,1],1750),([5,3,3,3,1,1,1],300)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108836x131050,node109200x131050,node124048x131050,by simp⟩

theorem node7696x8190 : directEndpoint [5,5,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (385 : ℤ) := by
  decide +kernel

theorem node32272x32762 : directEndpoint [5,5,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-714 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1],-616),([5,3,1,1,1,1,1],-945),([5,5,1,1,1],385)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8072x8190,node8080x8190,node7696x8190,by simp⟩

theorem node27152x32762 : directEndpoint [5,5,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-275 : ℤ) := by
  decide +kernel

theorem node125456x131050 : directEndpoint [5,5,2,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-288 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1,1,1],1232),([5,3,2,2,1,1,1],-45),([5,5,1,1,1,1,1],-714),([5,5,2,2,1],-275)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31368x32762,node31376x32762,node32272x32762,node27152x32762,by simp⟩

theorem node436752x524202 : directEndpoint [5,5,2,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (3556 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,2,1],-1518),([5,3,2,2,2,2,1],1750),([5,5,2,2,1,1,1],-288)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109192x131050,node109200x131050,node125456x131050,by simp⟩

theorem node29200x32762 : directEndpoint [5,5,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (154 : ℤ) := by
  decide +kernel

theorem node127504x131050 : directEndpoint [5,5,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1944 : ℤ) := by
  refine certified_endpoint [([4,4,3,1,1,1,1],506),([5,3,3,1,1,1,1],-570),([5,5,1,1,1,1,1],-714),([5,5,3,1,1],154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31880x32762,node31888x32762,node32272x32762,node29200x32762,by simp⟩

theorem node102928x131050 : directEndpoint [5,5,3,3,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-44 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1],693),([5,3,3,3,1],220),([5,5,2,2,1],-275),([5,5,3,1,1],154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25736x32762,node25744x32762,node27152x32762,node29200x32762,by simp⟩

theorem node496144x524202 : directEndpoint [5,5,3,3,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (1152 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1,1,1],-2464),([5,3,3,3,1,1,1],300),([5,5,2,2,1,1,1],-288),([5,5,3,1,1,1,1],-1944),([5,5,3,3,1],-44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node124040x131050,node124048x131050,node125456x131050,node127504x131050,node102928x131050,by simp⟩

theorem node1741328x2096810 : directEndpoint [5,5,3,3,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-16240 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,2,1],6732),([5,3,3,3,2,2,1],-4800),([5,5,2,2,2,2,1],3556),([5,5,3,3,1,1,1],1152)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435336x524202,node435344x524202,node436752x524202,node496144x524202,by simp⟩

theorem node107024x131050 : directEndpoint [5,5,4,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-770 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,1],495),([5,5,2,2,1],-275)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node26760x32762,node27152x32762,by simp⟩

theorem node500240x524202 : directEndpoint [5,5,4,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (2484 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,1,1,1],-2002),([5,5,2,2,1,1,1],-288),([5,5,4,2,1],-770)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node125064x131050,node125456x131050,node107024x131050,by simp⟩

theorem node1745424x2096810 : directEndpoint [5,5,4,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-3570 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,2,2,1],4642),([5,5,2,2,2,2,1],3556),([5,5,4,2,1,1,1],2484)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node436360x524202,node436752x524202,node500240x524202,by simp⟩

theorem node401936x524202 : directEndpoint [5,5,4,4,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-528 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,1],-198),([5,5,3,3,1],-44),([5,5,4,2,1],-770)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node100488x131050,node102928x131050,node107024x131050,by simp⟩

theorem node1974800x2096810 : directEndpoint [5,5,4,4,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (1200 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,1,1,1],660),([5,5,3,3,1,1,1],1152),([5,5,4,2,1,1,1],2484),([5,5,4,4,1],-528)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node493704x524202,node496144x524202,node500240x524202,node401936x524202,by simp⟩

theorem node6955536x8387242 : directEndpoint [5,5,4,4,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (14220 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2,2,1],-2750),([5,5,3,3,2,2,1],-16240),([5,5,4,2,2,2,1],-3570),([5,5,4,4,1,1,1],1200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1738888x2096810,node1741328x2096810,node1745424x2096810,node1974800x2096810,by simp⟩

theorem node1745984x2096810 : directEndpoint [7,4,3,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node2003008x2096810 : directEndpoint [7,6,3,2,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node6983744x8387242 : directEndpoint [7,6,3,2,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([7,4,3,2,2,2,1],0),([7,6,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1745984x2096810,node2003008x2096810,by simp⟩

theorem node21776x32762 : directEndpoint [5,4,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-275 : ℤ) := by
  decide +kernel

theorem node18704x32762 : directEndpoint [5,4,3,3] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (495 : ℤ) := by
  decide +kernel

theorem node84240x131050 : directEndpoint [5,4,3,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (770 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],-275),([5,4,3,3],495)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x32762,node18704x32762,by simp⟩

theorem node5412x8190 : directEndpoint [3,3,3,2,2] [2,1,1,1,1,1,1,1,1,1,1,1] = (-528 : ℤ) := by
  decide +kernel

theorem node5456x8190 : directEndpoint [5,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1] = (-385 : ℤ) := by
  decide +kernel

theorem node5264x8190 : directEndpoint [5,3,3,2] [2,1,1,1,1,1,1,1,1,1,1,1] = (297 : ℤ) := by
  decide +kernel

theorem node21648x32762 : directEndpoint [5,3,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (154 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],-528),([5,2,2,2,2],-385),([5,3,3,1,1],0),([5,3,3,2],297)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x8190,node5456x8190,node7312x8190,node5264x8190,by simp⟩

theorem node28944x32762 : directEndpoint [5,4,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (220 : ℤ) := by
  decide +kernel

theorem node20752x32762 : directEndpoint [5,4,4,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (693 : ℤ) := by
  decide +kernel

theorem node86288x131050 : directEndpoint [5,4,4,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (44 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],154),([5,4,2,2,2],-275),([5,4,4,1,1],220),([5,4,4,2],693)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x32762,node21776x32762,node28944x32762,node20752x32762,by simp⟩

theorem node69904x131050 : directEndpoint [5,4,4,4] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (198 : ℤ) := by
  decide +kernel

theorem node332048x524202 : directEndpoint [5,4,4,4,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-528 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2],770),([5,4,4,2,2],44),([5,4,4,4],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84240x131050,node86288x131050,node69904x131050,by simp⟩

theorem node21824x32762 : directEndpoint [7,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-714 : ℤ) := by
  decide +kernel

theorem node29760x32762 : directEndpoint [7,4,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem node21568x32762 : directEndpoint [7,4,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  decide +kernel

theorem node87104x131050 : directEndpoint [7,4,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (288 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],-275),([7,2,2,2,2],-714),([7,4,2,1,1],-45),([7,4,2,2],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x32762,node21824x32762,node29760x32762,node21568x32762,by simp⟩

theorem node25664x32762 : directEndpoint [7,4,3,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (2739 : ℤ) := by
  decide +kernel

theorem node74816x131050 : directEndpoint [7,4,3,3] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (2002 : ℤ) := by
  refine certified_endpoint [([5,4,3,3],495),([7,4,2,2],1232),([7,4,3,1],2739)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18704x32762,node21568x32762,node25664x32762,by simp⟩

theorem node336960x524202 : directEndpoint [7,4,3,3,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (2484 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2],770),([7,4,2,2,2],288),([7,4,3,3],2002)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84240x131050,node87104x131050,node74816x131050,by simp⟩

theorem node29248x32762 : directEndpoint [7,3,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-570 : ℤ) := by
  decide +kernel

theorem node21056x32762 : directEndpoint [7,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (506 : ℤ) := by
  decide +kernel

theorem node86592x131050 : directEndpoint [7,3,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (1944 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],154),([7,2,2,2,2],-714),([7,3,3,1,1],-570),([7,3,3,2],506)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x32762,node21824x32762,node29248x32762,node21056x32762,by simp⟩

theorem node17472x32762 : directEndpoint [7,4,4] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (1045 : ℤ) := by
  decide +kernel

theorem node115776x131050 : directEndpoint [7,4,4,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-300 : ℤ) := by
  refine certified_endpoint [([5,4,4,1,1],220),([7,3,3,1,1],-570),([7,4,2,1,1],-45),([7,4,4],1045)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node28944x32762,node29248x32762,node29760x32762,node17472x32762,by simp⟩

theorem node83008x131050 : directEndpoint [7,4,4,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (2464 : ℤ) := by
  refine certified_endpoint [([5,4,4,2],693),([7,3,3,2],506),([7,4,2,2],1232),([7,4,4],1045)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node20752x32762,node21056x32762,node21568x32762,node17472x32762,by simp⟩

theorem node345152x524202 : directEndpoint [7,4,4,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (1152 : ℤ) := by
  refine certified_endpoint [([5,4,4,2,2],44),([7,3,3,2,2],1944),([7,4,2,2,2],288),([7,4,4,1,1],-300),([7,4,4,2],2464)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86288x131050,node86592x131050,node87104x131050,node115776x131050,node83008x131050,by simp⟩

theorem node279616x524202 : directEndpoint [7,4,4,4] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (660 : ℤ) := by
  refine certified_endpoint [([5,4,4,4],198),([7,4,3,3],2002),([7,4,4,2],2464)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node69904x131050,node74816x131050,node83008x131050,by simp⟩

theorem node1328192x2096810 : directEndpoint [7,4,4,4,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1200 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2],-528),([7,4,3,3,2],2484),([7,4,4,2,2],1152),([7,4,4,4],660)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node332048x524202,node336960x524202,node345152x524202,node279616x524202,by simp⟩

theorem node118848x131050 : directEndpoint [7,6,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1750 : ℤ) := by
  decide +kernel

theorem node28736x32762 : directEndpoint [7,6,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (1419 : ℤ) := by
  decide +kernel

theorem node20544x32762 : directEndpoint [7,6,2] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (1705 : ℤ) := by
  decide +kernel

theorem node86080x131050 : directEndpoint [7,6,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (1518 : ℤ) := by
  refine certified_endpoint [([7,4,2,2],1232),([7,6,1,1],1419),([7,6,2],1705)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21568x32762,node28736x32762,node20544x32762,by simp⟩

theorem node348224x524202 : directEndpoint [7,6,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (3556 : ℤ) := by
  refine certified_endpoint [([7,4,2,2,2],288),([7,6,2,1,1],-1750),([7,6,2,2],1518)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node87104x131050,node118848x131050,node86080x131050,by simp⟩

theorem node102464x131050 : directEndpoint [7,6,3,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (4158 : ℤ) := by
  decide +kernel

theorem node299072x524202 : directEndpoint [7,6,3,3] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (4642 : ℤ) := by
  refine certified_endpoint [([7,4,3,3],2002),([7,6,2,2],1518),([7,6,3,1],4158)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node74816x131050,node86080x131050,node102464x131050,by simp⟩

theorem node1347648x2096810 : directEndpoint [7,6,3,3,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (3570 : ℤ) := by
  refine certified_endpoint [([7,4,3,3,2],2484),([7,6,2,2,2],3556),([7,6,3,3],4642)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336960x524202,node348224x524202,node299072x524202,by simp⟩

theorem node69696x131050 : directEndpoint [7,6,4] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (2750 : ℤ) := by
  decide +kernel

theorem node462912x524202 : directEndpoint [7,6,4,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-4800 : ℤ) := by
  refine certified_endpoint [([7,4,4,1,1],-300),([7,6,2,1,1],-1750),([7,6,4],2750)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node115776x131050,node118848x131050,node69696x131050,by simp⟩

theorem node331840x524202 : directEndpoint [7,6,4,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (6732 : ℤ) := by
  refine certified_endpoint [([7,4,4,2],2464),([7,6,2,2],1518),([7,6,4],2750)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node83008x131050,node86080x131050,node69696x131050,by simp⟩

theorem node1380416x2096810 : directEndpoint [7,6,4,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (16240 : ℤ) := by
  refine certified_endpoint [([7,4,4,2,2],1152),([7,6,2,2,2],3556),([7,6,4,1,1],-4800),([7,6,4,2],6732)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node345152x524202,node348224x524202,node462912x524202,node331840x524202,by simp⟩

theorem node1118272x2096810 : directEndpoint [7,6,4,4] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (2750 : ℤ) := by
  refine certified_endpoint [([7,4,4,4],660),([7,6,3,3],4642),([7,6,4,2],6732)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node279616x524202,node299072x524202,node331840x524202,by simp⟩

theorem node5312576x8387242 : directEndpoint [7,6,4,4,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (14220 : ℤ) := by
  refine certified_endpoint [([7,4,4,4,2],-1200),([7,6,3,3,2],3570),([7,6,4,2,2],16240),([7,6,4,4],2750)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1328192x2096810,node1347648x2096810,node1380416x2096810,node1118272x2096810,by simp⟩

theorem node55644224x67097940 : directEndpoint [7,6,4,4,2,2,1] [3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-28440 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,2,1],14220),([7,6,3,2,2,2,1],0),([7,6,4,4,2],14220)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6955536x8387242,node6983744x8387242,node5312576x8387242,by simp⟩

theorem pass67097940 : sourceCheck [3,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67097940]
  decide +kernel

#print axioms pass67097940
end
end KiwiLean.S0047.FiniteAtlas26
