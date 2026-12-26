import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas26Data
import KiwiLean.S0047.FiniteAtlas26Tree9

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas26
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node6826x6826 : directEndpoint [2,2,2,2,2,2,1] [2,2,2,2,2,2,1] = (5 : ℤ) := by
  decide +kernel

theorem node1962x1706 : directEndpoint [2,2,2,2,1,1,1] [2,2,2,2,2,1] = (-5 : ℤ) := by
  decide +kernel

theorem node2024x1706 : directEndpoint [4,2,1,1,1,1,1] [2,2,2,2,2,1] = (6 : ℤ) := by
  decide +kernel

theorem node1704x1706 : directEndpoint [4,2,2,2,1] [2,2,2,2,2,1] = (5 : ℤ) := by
  decide +kernel

theorem node7848x6826 : directEndpoint [4,2,2,2,1,1,1] [2,2,2,2,2,2,1] = (-16 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1],-5),([4,2,1,1,1,1,1],6),([4,2,2,2,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1962x1706,node2024x1706,node1704x1706,by simp⟩

theorem node27304x27306 : directEndpoint [4,2,2,2,2,2,1] [2,2,2,2,2,2,2,1] = (21 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1],5),([4,2,2,2,1,1,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6826x6826,node7848x6826,by simp⟩

theorem node6728x6826 : directEndpoint [4,3,3,2,1] [2,2,2,2,2,2,1] = (-5 : ℤ) := by
  decide +kernel

theorem node31304x27306 : directEndpoint [4,3,3,2,1,1,1] [2,2,2,2,2,2,2,1] = (21 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,1,1,1],-16),([4,3,3,2,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7848x6826,node6728x6826,by simp⟩

theorem node109128x109226 : directEndpoint [4,3,3,2,2,2,1] [2,2,2,2,2,2,2,2,1] = (-42 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1],21),([4,3,3,2,1,1,1],21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27304x27306,node31304x27306,by simp⟩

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

theorem node2032x1706 : directEndpoint [5,1,1,1,1,1,1] [2,2,2,2,2,1] = (-10 : ℤ) := by
  decide +kernel

theorem node1872x1706 : directEndpoint [5,2,2,1,1] [2,2,2,2,2,1] = (-20 : ℤ) := by
  decide +kernel

theorem node8016x6826 : directEndpoint [5,2,2,1,1,1,1] [2,2,2,2,2,2,1] = (40 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],10),([5,1,1,1,1,1,1],-10),([5,2,2,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x1706,node2032x1706,node1872x1706,by simp⟩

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

theorem node5412x6826 : directEndpoint [3,3,3,2,2] [2,2,2,2,2,2,1] = (-40 : ℤ) := by
  decide +kernel

theorem node5256x6826 : directEndpoint [4,4,3,2] [2,2,2,2,2,2,1] = (20 : ℤ) := by
  decide +kernel

theorem node21640x27306 : directEndpoint [4,4,3,2,2] [2,2,2,2,2,2,2,1] = (105 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],-40),([4,4,3,1,1],-45),([4,4,3,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x6826,node7304x6826,node5256x6826,by simp⟩

theorem node5456x6826 : directEndpoint [5,2,2,2,2] [2,2,2,2,2,2,1] = (45 : ℤ) := by
  decide +kernel

theorem node5264x6826 : directEndpoint [5,3,3,2] [2,2,2,2,2,2,1] = (-45 : ℤ) := by
  decide +kernel

theorem node21648x27306 : directEndpoint [5,3,3,2,2] [2,2,2,2,2,2,2,1] = (-210 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],-40),([5,2,2,2,2],45),([5,3,3,1,1],80),([5,3,3,2],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x6826,node5456x6826,node7312x6826,node5264x6826,by simp⟩

theorem node21008x27306 : directEndpoint [5,5,3,2] [2,2,2,2,2,2,2,1] = (-105 : ℤ) := by
  decide +kernel

theorem node86544x109226 : directEndpoint [5,5,3,2,2] [2,2,2,2,2,2,2,2,1] = (-630 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,2],105),([5,3,3,2,2],-210),([5,5,3,1,1],210),([5,5,3,2],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21640x27306,node21648x27306,node29200x27306,node21008x27306,by simp⟩

theorem node872976x873812 : directEndpoint [5,5,3,2,2,2,1] [3,2,2,2,2,2,2,2,2,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],-42),([5,5,3,1,1,1,1],-672),([5,5,3,2,2],-630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x109226,node127504x109226,node86544x109226,by simp⟩

theorem node664080x873812 : directEndpoint [5,5,4,4,2] [3,2,2,2,2,2,2,2,2,1] = (630 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2],-630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86544x109226,by simp⟩

theorem node6955536x6990500 : directEndpoint [5,5,4,4,2,2,1] [3,3,2,2,2,2,2,2,2,2,1] = (-630 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],0),([5,5,4,4,2],630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x873812,node664080x873812,by simp⟩

theorem node8128x6826 : directEndpoint [7,1,1,1,1,1,1] [2,2,2,2,2,2,1] = (-20 : ℤ) := by
  decide +kernel

theorem node7488x6826 : directEndpoint [7,2,2,1,1] [2,2,2,2,2,2,1] = (-45 : ℤ) := by
  decide +kernel

theorem node32064x27306 : directEndpoint [7,2,2,1,1,1,1] [2,2,2,2,2,2,2,1] = (105 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1],40),([7,1,1,1,1,1,1],-20),([7,2,2,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8016x6826,node8128x6826,node7488x6826,by simp⟩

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

theorem node5440x6826 : directEndpoint [7,2,2,2] [2,2,2,2,2,2,1] = (36 : ℤ) := by
  decide +kernel

theorem node21824x27306 : directEndpoint [7,2,2,2,2] [2,2,2,2,2,2,2,1] = (126 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],45),([7,2,2,1,1],-45),([7,2,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x6826,node7488x6826,node5440x6826,by simp⟩

theorem node21056x27306 : directEndpoint [7,3,3,2] [2,2,2,2,2,2,2,1] = (-126 : ℤ) := by
  refine certified_endpoint [([5,3,3,2],-45),([7,2,2,2],36),([7,3,3],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5264x6826,node5440x6826,node4672x6826,by simp⟩

theorem node86592x109226 : directEndpoint [7,3,3,2,2] [2,2,2,2,2,2,2,2,1] = (-672 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],-210),([7,2,2,2,2],126),([7,3,3,1,1],210),([7,3,3,2],-126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x27306,node21824x27306,node29248x27306,node21056x27306,by simp⟩

theorem node873024x873812 : directEndpoint [7,3,3,2,2,2,1] [3,2,2,2,2,2,2,2,2,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],-42),([7,3,3,1,1,1,1],-630),([7,3,3,2,2],-672)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x109226,node127552x109226,node86592x109226,by simp⟩

theorem node102464x109226 : directEndpoint [7,6,3,1] [2,2,2,2,2,2,2,2,1] = (-42 : ℤ) := by
  decide +kernel

theorem node1019968x873812 : directEndpoint [7,6,3,1,1,1,1] [3,2,2,2,2,2,2,2,2,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1,1,1],-672),([7,3,3,1,1,1,1],-630),([7,6,3,1],-42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127504x109226,node127552x109226,node102464x109226,by simp⟩

theorem node692288x873812 : directEndpoint [7,6,3,2,2] [3,2,2,2,2,2,2,2,2,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2],-630),([7,3,3,2,2],-672),([7,6,3,1],-42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86544x109226,node86592x109226,node102464x109226,by simp⟩

theorem node6983744x6990500 : directEndpoint [7,6,3,2,2,2,1] [3,3,2,2,2,2,2,2,2,2,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],0),([7,3,3,2,2,2,1],0),([7,6,3,1,1,1,1],0),([7,6,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x873812,node873024x873812,node1019968x873812,node692288x873812,by simp⟩

theorem node5312576x6990500 : directEndpoint [7,6,4,4,2] [3,3,2,2,2,2,2,2,2,2,1] = (-630 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2],630),([7,6,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node664080x873812,node692288x873812,by simp⟩

theorem node55644224x55924004 : directEndpoint [7,6,4,4,2,2,1] [3,3,3,2,2,2,2,2,2,2,2,1] = (1260 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,2,1],-630),([7,6,3,2,2,2,1],0),([7,6,4,4,2],-630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6955536x6990500,node6983744x6990500,node5312576x6990500,by simp⟩

theorem pass55924004 : sourceCheck [3,3,3,2,2,2,2,2,2,2,2,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x55924004]
  decide +kernel

theorem node4008x4094 : directEndpoint [4,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-576 : ℤ) := by
  decide +kernel

theorem node4040x4094 : directEndpoint [4,3,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-441 : ℤ) := by
  decide +kernel

theorem node3656x4094 : directEndpoint [4,3,3,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-252 : ℤ) := by
  decide +kernel

theorem node15944x16378 : directEndpoint [4,3,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (387 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1],-576),([4,3,1,1,1,1,1],-441),([4,3,3,1,1],-252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4008x4094,node4040x4094,node3656x4094,by simp⟩

theorem node10824x16378 : directEndpoint [4,3,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (387 : ℤ) := by
  decide +kernel

theorem node109128x131028 : directEndpoint [4,3,3,2,2,2,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],387),([4,3,3,2,2],387)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x16378,node10824x16378,by simp⟩

theorem node12816x16378 : directEndpoint [5,5,3,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (387 : ℤ) := by
  decide +kernel

theorem node127504x131028 : directEndpoint [5,5,3,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],387),([5,5,3,1],387)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x16378,node12816x16378,by simp⟩

theorem node86544x131028 : directEndpoint [5,5,3,2,2] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (-774 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2],387),([5,5,3,1],387)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10824x16378,node12816x16378,by simp⟩

theorem node872976x1048228 : directEndpoint [5,5,3,2,2,2,1] [3,3,2,2,1,1,1,1,1,1,1,1,1,1] = (774 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],0),([5,5,3,1,1,1,1],0),([5,5,3,2,2],-774)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x131028,node127504x131028,node86544x131028,by simp⟩

theorem node664080x1048228 : directEndpoint [5,5,4,4,2] [3,3,2,2,1,1,1,1,1,1,1,1,1,1] = (774 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2],-774)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86544x131028,by simp⟩

theorem node6955536x8385828 : directEndpoint [5,5,4,4,2,2,1] [3,3,3,2,2,1,1,1,1,1,1,1,1,1,1] = (-1548 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],774),([5,5,4,4,2],774)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x1048228,node664080x1048228,by simp⟩

theorem node12864x16378 : directEndpoint [7,3,3,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (387 : ℤ) := by
  decide +kernel

theorem node127552x131028 : directEndpoint [7,3,3,1,1,1,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (1350 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],387),([7,2,1,1,1,1,1],-576),([7,3,3,1],387)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x16378,node16192x16378,node12864x16378,by simp⟩

theorem node86592x131028 : directEndpoint [7,3,3,2,2] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2],387),([7,3,3,1],387)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10824x16378,node12864x16378,by simp⟩

theorem node873024x1048228 : directEndpoint [7,3,3,2,2,2,1] [3,3,2,2,1,1,1,1,1,1,1,1,1,1] = (1350 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],0),([7,3,3,1,1,1,1],1350),([7,3,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x131028,node127552x131028,node86592x131028,by simp⟩

theorem node102464x131028 : directEndpoint [7,6,3,1] [3,2,2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,1],387),([7,3,3,1],387)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12816x16378,node12864x16378,by simp⟩

theorem node1019968x1048228 : directEndpoint [7,6,3,1,1,1,1] [3,3,2,2,1,1,1,1,1,1,1,1,1,1] = (1350 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1,1,1],0),([7,3,3,1,1,1,1],1350),([7,6,3,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127504x131028,node127552x131028,node102464x131028,by simp⟩

theorem node692288x1048228 : directEndpoint [7,6,3,2,2] [3,3,2,2,1,1,1,1,1,1,1,1,1,1] = (774 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2],-774),([7,3,3,2,2],0),([7,6,3,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86544x131028,node86592x131028,node102464x131028,by simp⟩

theorem node6983744x8385828 : directEndpoint [7,6,3,2,2,2,1] [3,3,3,2,2,1,1,1,1,1,1,1,1,1,1] = (1152 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],774),([7,3,3,2,2,2,1],1350),([7,6,3,1,1,1,1],1350),([7,6,3,2,2],774)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x1048228,node873024x1048228,node1019968x1048228,node692288x1048228,by simp⟩

theorem node5312576x8385828 : directEndpoint [7,6,4,4,2] [3,3,3,2,2,1,1,1,1,1,1,1,1,1,1] = (-1548 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2],774),([7,6,3,2,2],774)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node664080x1048228,node692288x1048228,by simp⟩

theorem node55644224x67086628 : directEndpoint [7,6,4,4,2,2,1] [3,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1] = (1944 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,2,1],-1548),([7,6,3,2,2,2,1],1152),([7,6,4,4,2],-1548)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6955536x8385828,node6983744x8385828,node5312576x8385828,by simp⟩

theorem pass67086628 : sourceCheck [3,3,3,3,2,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67086628]
  decide +kernel

theorem node4008x4074 : directEndpoint [4,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem node4040x4074 : directEndpoint [4,3,1,1,1,1,1] [2,2,2,1,1,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node3656x4074 : directEndpoint [4,3,3,1,1] [2,2,2,1,1,1,1,1,1] = (-12 : ℤ) := by
  decide +kernel

theorem node15944x16298 : directEndpoint [4,3,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (3 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1],24),([4,3,1,1,1,1,1],15),([4,3,3,1,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4008x4074,node4040x4074,node3656x4074,by simp⟩

theorem node10824x16298 : directEndpoint [4,3,3,2,2] [2,2,2,2,1,1,1,1,1,1] = (3 : ℤ) := by
  decide +kernel

theorem node109128x130388 : directEndpoint [4,3,3,2,2,2,1] [3,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],3),([4,3,3,2,2],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x16298,node10824x16298,by simp⟩

theorem node12816x16298 : directEndpoint [5,5,3,1] [2,2,2,2,1,1,1,1,1,1] = (3 : ℤ) := by
  decide +kernel

theorem node127504x130388 : directEndpoint [5,5,3,1,1,1,1] [3,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],3),([5,5,3,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x16298,node12816x16298,by simp⟩

theorem node86544x130388 : directEndpoint [5,5,3,2,2] [3,2,2,2,2,1,1,1,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2],3),([5,5,3,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10824x16298,node12816x16298,by simp⟩

theorem node872976x1043108 : directEndpoint [5,5,3,2,2,2,1] [3,3,2,2,2,2,1,1,1,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],0),([5,5,3,1,1,1,1],0),([5,5,3,2,2],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x130388,node127504x130388,node86544x130388,by simp⟩

theorem node664080x1043108 : directEndpoint [5,5,4,4,2] [3,3,2,2,2,2,1,1,1,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86544x130388,by simp⟩

theorem node6955536x8344868 : directEndpoint [5,5,4,4,2,2,1] [3,3,3,2,2,2,2,1,1,1,1,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],6),([5,5,4,4,2],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x1043108,node664080x1043108,by simp⟩

theorem node12864x16298 : directEndpoint [7,3,3,1] [2,2,2,2,1,1,1,1,1,1] = (3 : ℤ) := by
  decide +kernel

theorem node127552x130388 : directEndpoint [7,3,3,1,1,1,1] [3,2,2,2,2,1,1,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],3),([7,2,1,1,1,1,1],96),([7,3,3,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x16298,node16192x16298,node12864x16298,by simp⟩

theorem node86592x130388 : directEndpoint [7,3,3,2,2] [3,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2],3),([7,3,3,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10824x16298,node12864x16298,by simp⟩

theorem node873024x1043108 : directEndpoint [7,3,3,2,2,2,1] [3,3,2,2,2,2,1,1,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],0),([7,3,3,1,1,1,1],-90),([7,3,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x130388,node127552x130388,node86592x130388,by simp⟩

theorem node102464x130388 : directEndpoint [7,6,3,1] [3,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,1],3),([7,3,3,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12816x16298,node12864x16298,by simp⟩

theorem node1019968x1043108 : directEndpoint [7,6,3,1,1,1,1] [3,3,2,2,2,2,1,1,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1,1,1],0),([7,3,3,1,1,1,1],-90),([7,6,3,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127504x130388,node127552x130388,node102464x130388,by simp⟩

theorem node692288x1043108 : directEndpoint [7,6,3,2,2] [3,3,2,2,2,2,1,1,1,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2],-6),([7,3,3,2,2],0),([7,6,3,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86544x130388,node86592x130388,node102464x130388,by simp⟩

theorem node6983744x8344868 : directEndpoint [7,6,3,2,2,2,1] [3,3,3,2,2,2,2,1,1,1,1,1,1] = (-192 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],6),([7,3,3,2,2,2,1],-90),([7,6,3,1,1,1,1],-90),([7,6,3,2,2],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x1043108,node873024x1043108,node1019968x1043108,node692288x1043108,by simp⟩

theorem node5312576x8344868 : directEndpoint [7,6,4,4,2] [3,3,3,2,2,2,2,1,1,1,1,1,1] = (-12 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2],6),([7,6,3,2,2],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node664080x1043108,node692288x1043108,by simp⟩

theorem node55644224x66758948 : directEndpoint [7,6,4,4,2,2,1] [3,3,3,3,2,2,2,2,1,1,1,1,1,1] = (216 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,2,1],-12),([7,6,3,2,2,2,1],-192),([7,6,4,4,2],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6955536x8344868,node6983744x8344868,node5312576x8344868,by simp⟩

theorem pass66758948 : sourceCheck [3,3,3,3,2,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x66758948]
  decide +kernel

theorem node4008x3754 : directEndpoint [4,2,2,1,1,1,1] [2,2,2,2,2,1,1] = (16 : ℤ) := by
  decide +kernel

theorem node4040x3754 : directEndpoint [4,3,1,1,1,1,1] [2,2,2,2,2,1,1] = (-9 : ℤ) := by
  decide +kernel

theorem node3656x3754 : directEndpoint [4,3,3,1,1] [2,2,2,2,2,1,1] = (20 : ℤ) := by
  decide +kernel

theorem node15944x15018 : directEndpoint [4,3,3,1,1,1,1] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1],16),([4,3,1,1,1,1,1],-9),([4,3,3,1,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4008x3754,node4040x3754,node3656x3754,by simp⟩

theorem node10824x15018 : directEndpoint [4,3,3,2,2] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem node109128x120148 : directEndpoint [4,3,3,2,2,2,1] [3,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],-45),([4,3,3,2,2],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x15018,node10824x15018,by simp⟩

theorem node12816x15018 : directEndpoint [5,5,3,1] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem node127504x120148 : directEndpoint [5,5,3,1,1,1,1] [3,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],-45),([5,5,3,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x15018,node12816x15018,by simp⟩

theorem node86544x120148 : directEndpoint [5,5,3,2,2] [3,2,2,2,2,2,2,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2],-45),([5,5,3,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10824x15018,node12816x15018,by simp⟩

theorem node872976x961188 : directEndpoint [5,5,3,2,2,2,1] [3,3,2,2,2,2,2,2,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],0),([5,5,3,1,1,1,1],0),([5,5,3,2,2],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x120148,node127504x120148,node86544x120148,by simp⟩

theorem node664080x961188 : directEndpoint [5,5,4,4,2] [3,3,2,2,2,2,2,2,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86544x120148,by simp⟩

theorem node6955536x7689508 : directEndpoint [5,5,4,4,2,2,1] [3,3,3,2,2,2,2,2,2,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],-90),([5,5,4,4,2],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x961188,node664080x961188,by simp⟩

theorem node16192x15018 : directEndpoint [7,2,1,1,1,1,1] [2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node12864x15018 : directEndpoint [7,3,3,1] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem node127552x120148 : directEndpoint [7,3,3,1,1,1,1] [3,2,2,2,2,2,2,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],-45),([7,2,1,1,1,1,1],0),([7,3,3,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x15018,node16192x15018,node12864x15018,by simp⟩

theorem node86592x120148 : directEndpoint [7,3,3,2,2] [3,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2],-45),([7,3,3,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10824x15018,node12864x15018,by simp⟩

theorem node873024x961188 : directEndpoint [7,3,3,2,2,2,1] [3,3,2,2,2,2,2,2,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],0),([7,3,3,1,1,1,1],-90),([7,3,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x120148,node127552x120148,node86592x120148,by simp⟩

theorem node102464x120148 : directEndpoint [7,6,3,1] [3,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,1],-45),([7,3,3,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12816x15018,node12864x15018,by simp⟩

theorem node1019968x961188 : directEndpoint [7,6,3,1,1,1,1] [3,3,2,2,2,2,2,2,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1,1,1],0),([7,3,3,1,1,1,1],-90),([7,6,3,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127504x120148,node127552x120148,node102464x120148,by simp⟩

theorem node692288x961188 : directEndpoint [7,6,3,2,2] [3,3,2,2,2,2,2,2,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2],90),([7,3,3,2,2],0),([7,6,3,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node86544x120148,node86592x120148,node102464x120148,by simp⟩

theorem node6983744x7689508 : directEndpoint [7,6,3,2,2,2,1] [3,3,3,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],-90),([7,3,3,2,2,2,1],-90),([7,6,3,1,1,1,1],-90),([7,6,3,2,2],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x961188,node873024x961188,node1019968x961188,node692288x961188,by simp⟩

theorem node5312576x7689508 : directEndpoint [7,6,4,4,2] [3,3,3,2,2,2,2,2,2,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2],-90),([7,6,3,2,2],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node664080x961188,node692288x961188,by simp⟩

theorem node55644224x61516068 : directEndpoint [7,6,4,4,2,2,1] [3,3,3,3,2,2,2,2,2,2,1,1] = (-360 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,2,1],180),([7,6,3,2,2,2,1],0),([7,6,4,4,2],180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6955536x7689508,node6983744x7689508,node5312576x7689508,by simp⟩

theorem pass61516068 : sourceCheck [3,3,3,3,2,2,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x61516068]
  decide +kernel

theorem node13584x16382 : directEndpoint [5,4,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node62736x65530 : directEndpoint [5,4,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2048 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,1,1,1],-3840),([5,4,1,1,1,1,1],-1792),([5,4,2,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15696x16382,node16144x16382,node13584x16382,by simp⟩

theorem node218384x262122 : directEndpoint [5,4,2,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4480 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],2432),([5,4,2,2,1,1,1],-2048)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x65530,node62736x65530,by simp⟩

theorem node51472x65530 : directEndpoint [5,4,3,3,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1408 : ℤ) := by
  decide +kernel

theorem node248080x262122 : directEndpoint [5,4,3,3,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2560 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,1,1,1],-2048),([5,4,3,1,1,1,1],-3200),([5,4,3,3,1],1408)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62736x65530,node63760x65530,node51472x65530,by simp⟩

theorem node870672x1048490 : directEndpoint [5,4,3,3,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1920 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1],4480),([5,4,3,3,1,1,1],-2560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218384x262122,node248080x262122,by simp⟩

theorem node53520x65530 : directEndpoint [5,4,4,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1408 : ℤ) := by
  decide +kernel

theorem node250128x262122 : directEndpoint [5,4,4,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-5184 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,1,1,1],1728),([5,4,2,2,1,1,1],-2048),([5,4,4,2,1],1408)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62608x65530,node62736x65530,node53520x65530,by simp⟩

theorem node872720x1048490 : directEndpoint [5,4,4,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (8896 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,2,1],768),([5,4,2,2,2,2,1],4480),([5,4,4,2,1,1,1],-5184)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218256x262122,node218384x262122,node250128x262122,by simp⟩

theorem node200976x262122 : directEndpoint [5,4,4,4,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,1],1408),([5,4,4,2,1],1408)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51472x65530,node53520x65530,by simp⟩

theorem node987408x1048490 : directEndpoint [5,4,4,4,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2624 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,1,1,1],-2560),([5,4,4,2,1,1,1],-5184),([5,4,4,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node248080x262122,node250128x262122,node200976x262122,by simp⟩

theorem node3477776x4193962 : directEndpoint [5,4,4,4,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (13440 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2,2,1],-1920),([5,4,4,2,2,2,1],8896),([5,4,4,4,1,1,1],-2624)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node870672x1048490,node872720x1048490,node987408x1048490,by simp⟩

theorem node54336x65530 : directEndpoint [7,4,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2048 : ℤ) := by
  decide +kernel

theorem node205888x262122 : directEndpoint [7,4,3,3,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (5184 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,1],1408),([7,4,2,2,1],-2048),([7,4,3,1,1],1728)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51472x65530,node54336x65530,node58432x65530,by simp⟩

theorem node214080x262122 : directEndpoint [7,4,4,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (2560 : ℤ) := by
  refine certified_endpoint [([5,4,4,2,1],1408),([7,3,3,2,1],-3200),([7,4,2,2,1],-2048)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node53520x65530,node53824x65530,node54336x65530,by simp⟩

theorem node803904x1048490 : directEndpoint [7,4,4,4,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2624 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,1],0),([7,4,3,3,1],5184),([7,4,4,2,1],2560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node200976x262122,node205888x262122,node214080x262122,by simp⟩

theorem node217152x262122 : directEndpoint [7,6,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-4480 : ℤ) := by
  refine certified_endpoint [([7,4,2,2,1],-2048),([7,6,1,1,1],2432)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54336x65530,node61504x65530,by simp⟩

theorem node823360x1048490 : directEndpoint [7,6,3,3,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (8896 : ℤ) := by
  refine certified_endpoint [([7,4,3,3,1],5184),([7,6,2,2,1],-4480),([7,6,3,1,1],-768)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205888x262122,node217152x262122,node233536x262122,by simp⟩

theorem node856128x1048490 : directEndpoint [7,6,4,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1920 : ℤ) := by
  refine certified_endpoint [([7,4,4,2,1],2560),([7,6,2,2,1],-4480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node214080x262122,node217152x262122,by simp⟩

theorem node3215424x4193962 : directEndpoint [7,6,4,4,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-13440 : ℤ) := by
  refine certified_endpoint [([7,4,4,4,1],-2624),([7,6,3,3,1],8896),([7,6,4,2,1],-1920)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node803904x1048490,node823360x1048490,node856128x1048490,by simp⟩

theorem node55644224x67103400 : directEndpoint [7,6,4,4,2,2,1] [4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-26880 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2,2,1],13440),([7,6,4,4,1],-13440)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3477776x4193962,node3215424x4193962,by simp⟩

theorem pass67103400 : sourceCheck [4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67103400]
  decide +kernel

#print axioms pass67103400
end
end KiwiLean.S0047.FiniteAtlas26
