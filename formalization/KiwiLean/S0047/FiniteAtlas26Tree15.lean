import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas26Data
import KiwiLean.S0047.FiniteAtlas26Tree14

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas26
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node127552x130730 : directEndpoint [7,3,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],-102),([7,2,2,1,1,1,1],183),([7,3,1,1,1,1,1],183),([7,3,3,1,1],-102)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x32682,node32064x32682,node32320x32682,node29248x32682,by simp⟩

theorem node27200x32682 : directEndpoint [7,3,2,2,1] [2,2,2,2,1,1,1,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,1],90),([7,3,1,1,1],-120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6800x8170,node7744x8170,by simp⟩

theorem node102976x130730 : directEndpoint [7,3,3,3,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-420 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],-108),([7,3,2,2,1],210),([7,3,3,1,1],-102)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32682,node27200x32682,node29248x32682,by simp⟩

theorem node1741376x2091688 : directEndpoint [7,3,3,3,2,2,1] [4,2,2,2,2,2,1,1,1,1,1,1,1] = (-590 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1],-170),([7,3,3,1,1,1,1],0),([7,3,3,3,1],-420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108836x130730,node127552x130730,node102976x130730,by simp⟩

theorem node32016x32682 : directEndpoint [5,4,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1],120),([5,4,2,1,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8016x8170,node7440x8170,by simp⟩

theorem node127248x130730 : directEndpoint [5,4,4,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],-102),([5,4,2,1,1,1,1],210),([5,4,4,1,1],-108)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x32682,node32016x32682,node28944x32682,by simp⟩

theorem node2035776x2091688 : directEndpoint [7,6,4,1,1,1,1] [4,2,2,2,2,2,1,1,1,1,1,1,1] = (-590 : ℤ) := by
  refine certified_endpoint [([5,4,4,1,1,1,1],420),([7,3,3,1,1,1,1],0),([7,6,4],170)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127248x130730,node127552x130730,node69696x130730,by simp⟩

theorem node55644224x66934032 : directEndpoint [7,6,4,4,2,2,1] [5,4,2,2,2,2,2,1,1,1,1,1,1,1] = (-1180 : ℤ) := by
  refine certified_endpoint [([7,3,3,3,2,2,1],-590),([7,6,4,1,1,1,1],-590)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1741376x2091688,node2035776x2091688,by simp⟩

theorem pass66934032 : sourceCheck [5,4,2,2,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x66934032]
  decide +kernel

theorem node127552x125610 : directEndpoint [7,3,3,1,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],30),([7,2,2,1,1,1,1],15),([7,3,1,1,1,1,1],15),([7,3,3,1,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x31402,node32064x31402,node32320x31402,node29248x31402,by simp⟩

theorem node27200x31402 : directEndpoint [7,3,2,2,1] [2,2,2,2,2,2,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,1],10),([7,3,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6800x7850,node7744x7850,by simp⟩

theorem node102976x125610 : directEndpoint [7,3,3,3,1] [2,2,2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],-20),([7,3,2,2,1],10),([7,3,3,1,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x31402,node27200x31402,node29248x31402,by simp⟩

theorem node1741376x2009768 : directEndpoint [7,3,3,3,2,2,1] [4,2,2,2,2,2,2,2,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1],-70),([7,3,3,1,1,1,1],0),([7,3,3,3,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108836x125610,node127552x125610,node102976x125610,by simp⟩

theorem node32016x31402 : directEndpoint [5,4,2,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1],0),([5,4,2,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8016x7850,node7440x7850,by simp⟩

theorem node127248x125610 : directEndpoint [5,4,4,1,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],30),([5,4,2,1,1,1,1],10),([5,4,4,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x31402,node32016x31402,node28944x31402,by simp⟩

theorem node2035776x2009768 : directEndpoint [7,6,4,1,1,1,1] [4,2,2,2,2,2,2,2,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([5,4,4,1,1,1,1],0),([7,3,3,1,1,1,1],0),([7,6,4],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127248x125610,node127552x125610,node69696x125610,by simp⟩

theorem node55644224x64312592 : directEndpoint [7,6,4,4,2,2,1] [5,4,2,2,2,2,2,2,2,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([7,3,3,3,2,2,1],-70),([7,6,4,1,1,1,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1741376x2009768,node2035776x2009768,by simp⟩

theorem pass64312592 : sourceCheck [5,4,2,2,2,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x64312592]
  decide +kernel

theorem node55644224x67087008 : directEndpoint [7,6,4,4,2,2,1] [6,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-2880 : ℤ) := by
  refine certified_endpoint [([7,3,3,2,2,2,1],-1440),([7,6,3,1,1,1,1],1440)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node873024x1048234,node1019968x1048234,by simp⟩

theorem pass67087008 : sourceCheck [6,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67087008]
  decide +kernel

theorem node55644224x66759328 : directEndpoint [7,6,4,4,2,2,1] [6,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-3360 : ℤ) := by
  refine certified_endpoint [([7,3,3,2,2,2,1],-1680),([7,6,3,1,1,1,1],1680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node873024x1043114,node1019968x1043114,by simp⟩

theorem pass66759328 : sourceCheck [6,2,2,2,2,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x66759328]
  decide +kernel

theorem node873024x1048404 : directEndpoint [7,3,3,2,2,2,1] [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-6102 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],-4158),([7,3,3,1,1,1,1],0),([7,3,3,2,2],1944)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x131050,node127552x131050,node86592x131050,by simp⟩

theorem node1019968x1048404 : directEndpoint [7,6,3,1,1,1,1] [3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (6102 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1,1,1],-1944),([7,3,3,1,1,1,1],0),([7,6,3,1],4158)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127504x131050,node127552x131050,node102464x131050,by simp⟩

theorem node55644224x67097888 : directEndpoint [7,6,4,4,2,2,1] [6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-12204 : ℤ) := by
  refine certified_endpoint [([7,3,3,2,2,2,1],-6102),([7,6,3,1,1,1,1],6102)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node873024x1048404,node1019968x1048404,by simp⟩

theorem pass67097888 : sourceCheck [6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67097888]
  decide +kernel

theorem node873024x1045844 : directEndpoint [7,3,3,2,2,2,1] [3,2,2,2,2,2,1,1,1,1,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],54),([7,3,3,1,1,1,1],0),([7,3,3,2,2],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x130730,node127552x130730,node86592x130730,by simp⟩

theorem node1019968x1045844 : directEndpoint [7,6,3,1,1,1,1] [3,2,2,2,2,2,1,1,1,1,1,1,1] = (-30 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1,1,1],-24),([7,3,3,1,1,1,1],0),([7,6,3,1],-54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127504x130730,node127552x130730,node102464x130730,by simp⟩

theorem node55644224x66934048 : directEndpoint [7,6,4,4,2,2,1] [6,3,2,2,2,2,2,1,1,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([7,3,3,2,2,2,1],30),([7,6,3,1,1,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node873024x1045844,node1019968x1045844,by simp⟩

theorem pass66934048 : sourceCheck [6,3,2,2,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x66934048]
  decide +kernel

theorem node873024x1004884 : directEndpoint [7,3,3,2,2,2,1] [3,2,2,2,2,2,2,2,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,2,1],42),([7,3,3,1,1,1,1],0),([7,3,3,2,2],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node109128x125610,node127552x125610,node86592x125610,by simp⟩

theorem node1019968x1004884 : directEndpoint [7,6,3,1,1,1,1] [3,2,2,2,2,2,2,2,1,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1,1,1],168),([7,3,3,1,1,1,1],0),([7,6,3,1],-42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127504x125610,node127552x125610,node102464x125610,by simp⟩

theorem node55644224x64312608 : directEndpoint [7,6,4,4,2,2,1] [6,3,2,2,2,2,2,2,2,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([7,3,3,2,2,2,1],210),([7,6,3,1,1,1,1],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node873024x1004884,node1019968x1004884,by simp⟩

theorem pass64312608 : sourceCheck [6,3,2,2,2,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x64312608]
  decide +kernel

theorem node55644224x66934080 : directEndpoint [7,6,4,4,2,2,1] [7,2,2,2,2,2,2,1,1,1,1,1,1,1] = (1640 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1],-820),([7,6,4,1,1],-820)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435344x522922,node462912x522922,by simp⟩

theorem pass66934080 : sourceCheck [7,2,2,2,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x66934080]
  decide +kernel

theorem node55644224x64312640 : directEndpoint [7,6,4,4,2,2,1] [7,2,2,2,2,2,2,2,2,1,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1],-280),([7,6,4,1,1],-280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435344x502442,node462912x502442,by simp⟩

theorem pass64312640 : sourceCheck [7,2,2,2,2,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x64312640]
  decide +kernel

#print axioms pass64312640
end
end KiwiLean.S0047.FiniteAtlas26
