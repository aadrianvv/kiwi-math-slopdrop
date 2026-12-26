import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas26Data
import KiwiLean.S0047.FiniteAtlas26Tree7

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas26
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node54564x65530 : directEndpoint [3,3,3,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4928 : ℤ) := by
  decide +kernel

theorem node62600x65530 : directEndpoint [4,4,3,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (5632 : ℤ) := by
  decide +kernel

theorem node218248x262122 : directEndpoint [4,4,3,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-10560 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,2,1],4928),([4,4,3,2,1,1,1],5632)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54564x65530,node62600x65530,by simp⟩

theorem node54608x65530 : directEndpoint [5,2,2,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (2432 : ℤ) := by
  decide +kernel

theorem node15652x16382 : directEndpoint [3,3,3,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-3520 : ℤ) := by
  decide +kernel

theorem node15696x16382 : directEndpoint [5,2,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-3840 : ℤ) := by
  decide +kernel

theorem node13456x16382 : directEndpoint [5,3,3,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1408 : ℤ) := by
  decide +kernel

theorem node62608x65530 : directEndpoint [5,3,3,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1728 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,1,1,1],-3520),([5,2,2,2,1,1,1],-3840),([5,3,3,2,1],-1408)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15652x16382,node15696x16382,node13456x16382,by simp⟩

theorem node218256x262122 : directEndpoint [5,3,3,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (768 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,2,1],4928),([5,2,2,2,2,2,1],2432),([5,3,3,2,1,1,1],1728)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54564x65530,node54608x65530,node62608x65530,by simp⟩

theorem node53776x65530 : directEndpoint [5,5,3,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (704 : ℤ) := by
  decide +kernel

theorem node250384x262122 : directEndpoint [5,5,3,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-4608 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,1,1,1],5632),([5,3,3,2,1,1,1],1728),([5,5,3,2,1],704)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62600x65530,node62608x65530,node53776x65530,by simp⟩

theorem node872976x1048490 : directEndpoint [5,5,3,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (15936 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,2,2,1],-10560),([5,3,3,2,2,2,1],768),([5,5,3,2,1,1,1],-4608)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218248x262122,node218256x262122,node250384x262122,by simp⟩

theorem node42120x65530 : directEndpoint [4,4,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (2376 : ℤ) := by
  decide +kernel

theorem node10824x16382 : directEndpoint [4,3,3,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2673 : ℤ) := by
  decide +kernel

theorem node10888x16382 : directEndpoint [4,4,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1650 : ℤ) := by
  decide +kernel

theorem node14472x16382 : directEndpoint [4,4,4,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-165 : ℤ) := by
  decide +kernel

theorem node10376x16382 : directEndpoint [4,4,4,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (132 : ℤ) := by
  decide +kernel

theorem node43144x65530 : directEndpoint [4,4,4,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1320 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2],-2673),([4,4,2,2,2],-1650),([4,4,4,1,1],-165),([4,4,4,2],132)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10824x16382,node10888x16382,node14472x16382,node10376x16382,by simp⟩

theorem node34952x65530 : directEndpoint [4,4,4,4] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (264 : ℤ) := by
  decide +kernel

theorem node166024x262122 : directEndpoint [4,4,4,4,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-792 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2],2376),([4,4,4,2,2],1320),([4,4,4,4],264)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42120x65530,node43144x65530,node34952x65530,by simp⟩

theorem node42128x65530 : directEndpoint [5,3,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  decide +kernel

theorem node10896x16382 : directEndpoint [5,3,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1925 : ℤ) := by
  decide +kernel

theorem node14864x16382 : directEndpoint [5,5,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (1925 : ℤ) := by
  decide +kernel

theorem node10768x16382 : directEndpoint [5,5,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (1650 : ℤ) := by
  decide +kernel

theorem node43536x65530 : directEndpoint [5,5,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-550 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],-1650),([5,3,2,2,2],-1925),([5,5,2,1,1],1925),([5,5,2,2],1650)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x16382,node10896x16382,node14864x16382,node10768x16382,by simp⟩

theorem node37392x65530 : directEndpoint [5,5,3,3] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1320 : ℤ) := by
  decide +kernel

theorem node168464x262122 : directEndpoint [5,5,3,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (726 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2],2376),([5,3,3,3,2],1232),([5,5,2,2,2],-550),([5,5,3,3],1320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42120x65530,node42128x65530,node43536x65530,node37392x65530,by simp⟩

theorem node57872x65530 : directEndpoint [5,5,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  decide +kernel

theorem node41488x65530 : directEndpoint [5,5,4,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (2376 : ℤ) := by
  decide +kernel

theorem node172560x262122 : directEndpoint [5,5,4,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-726 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,2],1320),([5,5,2,2,2],-550),([5,5,4,1,1],1232),([5,5,4,2],2376)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43144x65530,node43536x65530,node57872x65530,node41488x65530,by simp⟩

theorem node139792x262122 : directEndpoint [5,5,4,4] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (792 : ℤ) := by
  refine certified_endpoint [([4,4,4,4],264),([5,5,3,3],1320),([5,5,4,2],2376)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node34952x65530,node37392x65530,node41488x65530,by simp⟩

theorem node664080x1048490 : directEndpoint [5,5,4,4,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (132 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2],-792),([5,5,3,3,2],726),([5,5,4,2,2],-726),([5,5,4,4],792)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node166024x262122,node168464x262122,node172560x262122,node139792x262122,by simp⟩

theorem node6955536x8387924 : directEndpoint [5,5,4,4,2,2,1] [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-16068 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],15936),([5,5,4,4,2],132)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x1048490,node664080x1048490,by simp⟩

theorem node16192x16382 : directEndpoint [7,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node13632x16382 : directEndpoint [7,2,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (1792 : ℤ) := by
  decide +kernel

theorem node62784x65530 : directEndpoint [7,2,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-5632 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,1,1,1],-3840),([7,2,1,1,1,1,1],0),([7,2,2,2,1],1792)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15696x16382,node16192x16382,node13632x16382,by simp⟩

theorem node218432x262122 : directEndpoint [7,2,2,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (8064 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],2432),([7,2,2,2,1,1,1],-5632)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x65530,node62784x65530,by simp⟩

theorem node53824x65530 : directEndpoint [7,3,3,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-3200 : ℤ) := by
  decide +kernel

theorem node250432x262122 : directEndpoint [7,3,3,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (10560 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,1,1,1],1728),([7,2,2,2,1,1,1],-5632),([7,3,3,2,1],-3200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62608x65530,node62784x65530,node53824x65530,by simp⟩

theorem node873024x1048490 : directEndpoint [7,3,3,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-17856 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,2,1],768),([7,2,2,2,2,2,1],8064),([7,3,3,2,1,1,1],10560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218256x262122,node218432x262122,node250432x262122,by simp⟩

theorem node63760x65530 : directEndpoint [5,4,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-3200 : ℤ) := by
  decide +kernel

theorem node16144x16382 : directEndpoint [5,4,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1792 : ℤ) := by
  decide +kernel

theorem node15424x16382 : directEndpoint [7,4,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (3840 : ℤ) := by
  decide +kernel

theorem node64576x65530 : directEndpoint [7,4,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-5632 : ℤ) := by
  refine certified_endpoint [([5,4,1,1,1,1,1],-1792),([7,2,1,1,1,1,1],0),([7,4,1,1,1],3840)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16144x16382,node16192x16382,node15424x16382,by simp⟩

theorem node58432x65530 : directEndpoint [7,4,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1728 : ℤ) := by
  decide +kernel

theorem node255040x262122 : directEndpoint [7,4,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-10560 : ℤ) := by
  refine certified_endpoint [([5,4,3,1,1,1,1],-3200),([7,4,1,1,1,1,1],-5632),([7,4,3,1,1],1728)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63760x65530,node64576x65530,node58432x65530,by simp⟩

theorem node61504x65530 : directEndpoint [7,6,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (2432 : ℤ) := by
  decide +kernel

theorem node258112x262122 : directEndpoint [7,6,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-8064 : ℤ) := by
  refine certified_endpoint [([7,4,1,1,1,1,1],-5632),([7,6,1,1,1],2432)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64576x65530,node61504x65530,by simp⟩

theorem node36928x65530 : directEndpoint [7,6,3] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4928 : ℤ) := by
  decide +kernel

theorem node233536x262122 : directEndpoint [7,6,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-768 : ℤ) := by
  refine certified_endpoint [([7,4,3,1,1],1728),([7,6,1,1,1],2432),([7,6,3],4928)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node58432x65530,node61504x65530,node36928x65530,by simp⟩

theorem node1019968x1048490 : directEndpoint [7,6,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-17856 : ℤ) := by
  refine certified_endpoint [([7,4,3,1,1,1,1],-10560),([7,6,1,1,1,1,1],-8064),([7,6,3,1,1],-768)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node255040x262122,node258112x262122,node233536x262122,by simp⟩

theorem node43280x65530 : directEndpoint [5,4,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (704 : ℤ) := by
  decide +kernel

theorem node42048x65530 : directEndpoint [7,4,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (5632 : ℤ) := by
  decide +kernel

theorem node173120x262122 : directEndpoint [7,4,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4608 : ℤ) := by
  refine certified_endpoint [([5,4,3,2,2],704),([7,4,3,1,1],1728),([7,4,3,2],5632)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43280x65530,node58432x65530,node42048x65530,by simp⟩

theorem node168000x262122 : directEndpoint [7,6,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (10560 : ℤ) := by
  decide +kernel

theorem node692288x1048490 : directEndpoint [7,6,3,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (15936 : ℤ) := by
  refine certified_endpoint [([7,4,3,2,2],4608),([7,6,3,1,1],-768),([7,6,3,2],10560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node173120x262122,node233536x262122,node168000x262122,by simp⟩

theorem node6983744x8387924 : directEndpoint [7,6,3,2,2,2,1] [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-67584 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],15936),([7,3,3,2,2,2,1],-17856),([7,6,3,1,1,1,1],-17856),([7,6,3,2,2],15936)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x1048490,node873024x1048490,node1019968x1048490,node692288x1048490,by simp⟩

theorem node5312576x8387924 : directEndpoint [7,6,4,4,2] [3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-16068 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2],132),([7,6,3,2,2],15936)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node664080x1048490,node692288x1048490,by simp⟩

theorem node55644224x67103396 : directEndpoint [7,6,4,4,2,2,1] [3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (99720 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,2,1],-16068),([7,6,3,2,2,2,1],-67584),([7,6,4,4,2],-16068)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6955536x8387924,node6983744x8387924,node5312576x8387924,by simp⟩

theorem pass67103396 : sourceCheck [3,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67103396]
  decide +kernel

theorem node13652x16362 : directEndpoint [3,2,2,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1] = (-128 : ℤ) := by
  decide +kernel

theorem node15652x16362 : directEndpoint [3,3,3,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-192 : ℤ) := by
  decide +kernel

theorem node54564x65450 : directEndpoint [3,3,3,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (320 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1],-128),([3,3,3,2,1,1,1],-192)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13652x16362,node15652x16362,by simp⟩

theorem node62600x65450 : directEndpoint [4,4,3,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (256 : ℤ) := by
  decide +kernel

theorem node218248x261802 : directEndpoint [4,4,3,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-576 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,2,1],320),([4,4,3,2,1,1,1],256)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54564x65450,node62600x65450,by simp⟩

theorem node3924x4090 : directEndpoint [3,2,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1] = (128 : ℤ) := by
  decide +kernel

theorem node4048x4090 : directEndpoint [5,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1] = (-64 : ℤ) := by
  decide +kernel

theorem node3408x4090 : directEndpoint [5,2,2,2,1] [2,2,1,1,1,1,1,1,1,1] = (-64 : ℤ) := by
  decide +kernel

theorem node15696x16362 : directEndpoint [5,2,2,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (256 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,1,1,1],128),([5,2,1,1,1,1,1],-64),([5,2,2,2,1],-64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3924x4090,node4048x4090,node3408x4090,by simp⟩

theorem node54608x65450 : directEndpoint [5,2,2,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-384 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1],-128),([5,2,2,2,1,1,1],256)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13652x16362,node15696x16362,by simp⟩

theorem node13456x16362 : directEndpoint [5,3,3,2,1] [2,2,2,1,1,1,1,1,1,1,1] = (128 : ℤ) := by
  decide +kernel

theorem node62608x65450 : directEndpoint [5,3,3,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-576 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,1,1,1],-192),([5,2,2,2,1,1,1],256),([5,3,3,2,1],128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15652x16362,node15696x16362,node13456x16362,by simp⟩

theorem node218256x261802 : directEndpoint [5,3,3,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (1280 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,2,1],320),([5,2,2,2,2,2,1],-384),([5,3,3,2,1,1,1],-576)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54564x65450,node54608x65450,node62608x65450,by simp⟩

theorem node53776x65450 : directEndpoint [5,5,3,2,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (192 : ℤ) := by
  decide +kernel

theorem node250384x261802 : directEndpoint [5,5,3,2,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1024 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,1,1,1],256),([5,3,3,2,1,1,1],-576),([5,5,3,2,1],192)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62600x65450,node62608x65450,node53776x65450,by simp⟩

theorem node872976x1047210 : directEndpoint [5,5,3,2,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (2880 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,2,2,1],-576),([5,3,3,2,2,2,1],1280),([5,5,3,2,1,1,1],-1024)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218248x261802,node218256x261802,node250384x261802,by simp⟩

theorem node10532x16362 : directEndpoint [3,3,3,3,2] [2,2,2,1,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  decide +kernel

theorem node2724x4090 : directEndpoint [3,3,2,2,2] [2,2,1,1,1,1,1,1,1,1] = (56 : ℤ) := by
  decide +kernel

theorem node2728x4090 : directEndpoint [4,2,2,2,2] [2,2,1,1,1,1,1,1,1,1] = (29 : ℤ) := by
  decide +kernel

theorem node3720x4090 : directEndpoint [4,4,2,1,1] [2,2,1,1,1,1,1,1,1,1] = (-21 : ℤ) := by
  decide +kernel

theorem node2696x4090 : directEndpoint [4,4,2,2] [2,2,1,1,1,1,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem node10888x16362 : directEndpoint [4,4,2,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2],56),([4,2,2,2,2],29),([4,4,2,1,1],-21),([4,4,2,2],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2724x4090,node2728x4090,node3720x4090,node2696x4090,by simp⟩

theorem node9352x16362 : directEndpoint [4,4,3,3] [2,2,2,1,1,1,1,1,1,1,1] = (4 : ℤ) := by
  decide +kernel

theorem node42120x65450 : directEndpoint [4,4,3,3,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],-42),([4,4,2,2,2],10),([4,4,3,3],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16362,node10888x16362,node9352x16362,by simp⟩

theorem node10824x16362 : directEndpoint [4,3,3,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (-9 : ℤ) := by
  decide +kernel

theorem node14472x16362 : directEndpoint [4,4,4,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-49 : ℤ) := by
  decide +kernel

theorem node10376x16362 : directEndpoint [4,4,4,2] [2,2,2,1,1,1,1,1,1,1,1] = (-4 : ℤ) := by
  decide +kernel

theorem node43144x65450 : directEndpoint [4,4,4,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (64 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2],-9),([4,4,2,2,2],10),([4,4,4,1,1],-49),([4,4,4,2],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10824x16362,node10888x16362,node14472x16362,node10376x16362,by simp⟩

theorem node34952x65450 : directEndpoint [4,4,4,4] [2,2,2,2,1,1,1,1,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([4,4,3,3],4),([4,4,4,2],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9352x16362,node10376x16362,by simp⟩

theorem node166024x261802 : directEndpoint [4,4,4,4,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2],36),([4,4,4,2,2],64),([4,4,4,4],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42120x65450,node43144x65450,node34952x65450,by simp⟩

theorem node10896x16362 : directEndpoint [5,3,2,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (175 : ℤ) := by
  decide +kernel

theorem node9360x16362 : directEndpoint [5,3,3,3] [2,2,2,1,1,1,1,1,1,1,1] = (49 : ℤ) := by
  decide +kernel

theorem node42128x65450 : directEndpoint [5,3,3,3,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],-42),([5,3,2,2,2],175),([5,3,3,3],49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16362,node10896x16362,node9360x16362,by simp⟩

theorem node14864x16362 : directEndpoint [5,5,2,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-175 : ℤ) := by
  decide +kernel

theorem node10768x16362 : directEndpoint [5,5,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem node43536x65450 : directEndpoint [5,5,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (330 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],10),([5,3,2,2,2],175),([5,5,2,1,1],-175),([5,5,2,2],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x16362,node10896x16362,node14864x16362,node10768x16362,by simp⟩

theorem node12816x16362 : directEndpoint [5,5,3,1] [2,2,2,1,1,1,1,1,1,1,1] = (9 : ℤ) := by
  decide +kernel

theorem node37392x65450 : directEndpoint [5,5,3,3] [2,2,2,2,1,1,1,1,1,1,1,1] = (64 : ℤ) := by
  refine certified_endpoint [([4,4,3,3],4),([5,3,3,3],49),([5,5,2,2],-10),([5,5,3,1],9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9352x16362,node9360x16362,node10768x16362,node12816x16362,by simp⟩

theorem node168464x261802 : directEndpoint [5,5,3,3,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-470 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2],36),([5,3,3,3,2],-168),([5,5,2,2,2],330),([5,5,3,3],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42120x65450,node42128x65450,node43536x65450,node37392x65450,by simp⟩

theorem node8720x16362 : directEndpoint [5,5,4] [2,2,2,1,1,1,1,1,1,1,1] = (42 : ℤ) := by
  decide +kernel

theorem node57872x65450 : directEndpoint [5,5,4,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],-49),([5,5,2,1,1],-175),([5,5,4],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x16362,node14864x16362,node8720x16362,by simp⟩

theorem node41488x65450 : directEndpoint [5,5,4,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([4,4,4,2],-4),([5,5,2,2],-10),([5,5,4],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10376x16362,node10768x16362,node8720x16362,by simp⟩

theorem node172560x261802 : directEndpoint [5,5,4,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (470 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,2],64),([5,5,2,2,2],330),([5,5,4,1,1],-168),([5,5,4,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43144x65450,node43536x65450,node57872x65450,node41488x65450,by simp⟩

theorem node139792x261802 : directEndpoint [5,5,4,4] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([4,4,4,4],-8),([5,5,3,3],64),([5,5,4,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node34952x65450,node37392x65450,node41488x65450,by simp⟩

theorem node664080x1047210 : directEndpoint [5,5,4,4,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (900 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2],20),([5,5,3,3,2],-470),([5,5,4,2,2],470),([5,5,4,4],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node166024x261802,node168464x261802,node172560x261802,node139792x261802,by simp⟩

theorem node6955536x8377684 : directEndpoint [5,5,4,4,2,2,1] [3,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-3780 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],2880),([5,5,4,4,2],900)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x1047210,node664080x1047210,by simp⟩

theorem node16192x16362 : directEndpoint [7,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node13632x16362 : directEndpoint [7,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node62784x65450 : directEndpoint [7,2,2,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (256 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,1,1,1],256),([7,2,1,1,1,1,1],0),([7,2,2,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15696x16362,node16192x16362,node13632x16362,by simp⟩

theorem node218432x261802 : directEndpoint [7,2,2,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-640 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],-384),([7,2,2,2,1,1,1],256)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x65450,node62784x65450,by simp⟩

theorem node53824x65450 : directEndpoint [7,3,3,2,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (128 : ℤ) := by
  decide +kernel

theorem node250432x261802 : directEndpoint [7,3,3,2,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-960 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,1,1,1],-576),([7,2,2,2,1,1,1],256),([7,3,3,2,1],128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62608x65450,node62784x65450,node53824x65450,by simp⟩

theorem node873024x1047210 : directEndpoint [7,3,3,2,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (2880 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,2,1],1280),([7,2,2,2,2,2,1],-640),([7,3,3,2,1,1,1],-960)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218256x261802,node218432x261802,node250432x261802,by simp⟩

theorem node16144x16362 : directEndpoint [5,4,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node14608x16362 : directEndpoint [5,4,3,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-128 : ℤ) := by
  decide +kernel

theorem node63760x65450 : directEndpoint [5,4,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (128 : ℤ) := by
  refine certified_endpoint [([5,4,1,1,1,1,1],0),([5,4,3,1,1],-128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16144x16362,node14608x16362,by simp⟩

theorem node15424x16362 : directEndpoint [7,4,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-256 : ℤ) := by
  decide +kernel

theorem node64576x65450 : directEndpoint [7,4,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (256 : ℤ) := by
  refine certified_endpoint [([5,4,1,1,1,1,1],0),([7,2,1,1,1,1,1],0),([7,4,1,1,1],-256)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16144x16362,node16192x16362,node15424x16362,by simp⟩

theorem node9280x16362 : directEndpoint [7,4,3] [2,2,2,1,1,1,1,1,1,1,1] = (192 : ℤ) := by
  decide +kernel

theorem node58432x65450 : directEndpoint [7,4,3,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-576 : ℤ) := by
  refine certified_endpoint [([5,4,3,1,1],-128),([7,4,1,1,1],-256),([7,4,3],192)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14608x16362,node15424x16362,node9280x16362,by simp⟩

theorem node255040x261802 : directEndpoint [7,4,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (960 : ℤ) := by
  refine certified_endpoint [([5,4,3,1,1,1,1],128),([7,4,1,1,1,1,1],256),([7,4,3,1,1],-576)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63760x65450,node64576x65450,node58432x65450,by simp⟩

theorem node61504x65450 : directEndpoint [7,6,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-384 : ℤ) := by
  decide +kernel

theorem node258112x261802 : directEndpoint [7,6,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (640 : ℤ) := by
  refine certified_endpoint [([7,4,1,1,1,1,1],256),([7,6,1,1,1],-384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64576x65450,node61504x65450,by simp⟩

theorem node36928x65450 : directEndpoint [7,6,3] [2,2,2,2,1,1,1,1,1,1,1,1] = (320 : ℤ) := by
  decide +kernel

theorem node233536x261802 : directEndpoint [7,6,3,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1280 : ℤ) := by
  refine certified_endpoint [([7,4,3,1,1],-576),([7,6,1,1,1],-384),([7,6,3],320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node58432x65450,node61504x65450,node36928x65450,by simp⟩

theorem node1019968x1047210 : directEndpoint [7,6,3,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (2880 : ℤ) := by
  refine certified_endpoint [([7,4,3,1,1,1,1],960),([7,6,1,1,1,1,1],640),([7,6,3,1,1],-1280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node255040x261802,node258112x261802,node233536x261802,by simp⟩

theorem node43280x65450 : directEndpoint [5,4,3,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (192 : ℤ) := by
  decide +kernel

theorem node42048x65450 : directEndpoint [7,4,3,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (256 : ℤ) := by
  decide +kernel

theorem node173120x261802 : directEndpoint [7,4,3,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (1024 : ℤ) := by
  refine certified_endpoint [([5,4,3,2,2],192),([7,4,3,1,1],-576),([7,4,3,2],256)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43280x65450,node58432x65450,node42048x65450,by simp⟩

theorem node168000x261802 : directEndpoint [7,6,3,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (576 : ℤ) := by
  decide +kernel

theorem node692288x1047210 : directEndpoint [7,6,3,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (2880 : ℤ) := by
  refine certified_endpoint [([7,4,3,2,2],1024),([7,6,3,1,1],-1280),([7,6,3,2],576)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node173120x261802,node233536x261802,node168000x261802,by simp⟩

theorem node6983744x8377684 : directEndpoint [7,6,3,2,2,2,1] [3,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],2880),([7,3,3,2,2,2,1],2880),([7,6,3,1,1,1,1],2880),([7,6,3,2,2],2880)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x1047210,node873024x1047210,node1019968x1047210,node692288x1047210,by simp⟩

theorem node5312576x8377684 : directEndpoint [7,6,4,4,2] [3,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-3780 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2],900),([7,6,3,2,2],2880)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node664080x1047210,node692288x1047210,by simp⟩

theorem node55644224x67021476 : directEndpoint [7,6,4,4,2,2,1] [3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (7560 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,2,1],-3780),([7,6,3,2,2,2,1],0),([7,6,4,4,2],-3780)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6955536x8377684,node6983744x8377684,node5312576x8377684,by simp⟩

theorem pass67021476 : sourceCheck [3,3,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67021476]
  decide +kernel

theorem node13652x16042 : directEndpoint [3,2,2,2,2,2,1] [2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node15652x16042 : directEndpoint [3,3,3,2,1,1,1] [2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node54564x64170 : directEndpoint [3,3,3,2,2,2,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1],0),([3,3,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13652x16042,node15652x16042,by simp⟩

theorem node62600x64170 : directEndpoint [4,4,3,2,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node218248x256682 : directEndpoint [4,4,3,2,2,2,1] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,2,1],0),([4,4,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54564x64170,node62600x64170,by simp⟩

theorem node3924x4010 : directEndpoint [3,2,2,2,1,1,1] [2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node4048x4010 : directEndpoint [5,2,1,1,1,1,1] [2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node3408x4010 : directEndpoint [5,2,2,2,1] [2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node15696x16042 : directEndpoint [5,2,2,2,1,1,1] [2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,1,1,1],0),([5,2,1,1,1,1,1],0),([5,2,2,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3924x4010,node4048x4010,node3408x4010,by simp⟩

theorem node54608x64170 : directEndpoint [5,2,2,2,2,2,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1],0),([5,2,2,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13652x16042,node15696x16042,by simp⟩

theorem node13456x16042 : directEndpoint [5,3,3,2,1] [2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node62608x64170 : directEndpoint [5,3,3,2,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,1,1,1],0),([5,2,2,2,1,1,1],0),([5,3,3,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15652x16042,node15696x16042,node13456x16042,by simp⟩

theorem node218256x256682 : directEndpoint [5,3,3,2,2,2,1] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,2,1],0),([5,2,2,2,2,2,1],0),([5,3,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54564x64170,node54608x64170,node62608x64170,by simp⟩

theorem node53776x64170 : directEndpoint [5,5,3,2,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node250384x256682 : directEndpoint [5,5,3,2,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,1,1,1],0),([5,3,3,2,1,1,1],0),([5,5,3,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62600x64170,node62608x64170,node53776x64170,by simp⟩

theorem node872976x1026730 : directEndpoint [5,5,3,2,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,3,2,2,2,1],0),([5,3,3,2,2,2,1],0),([5,5,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218248x256682,node218256x256682,node250384x256682,by simp⟩

theorem node10532x16042 : directEndpoint [3,3,3,3,2] [2,2,2,2,2,1,1,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem node2724x4010 : directEndpoint [3,3,2,2,2] [2,2,2,2,1,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem node2728x4010 : directEndpoint [4,2,2,2,2] [2,2,2,2,1,1,1,1] = (-3 : ℤ) := by
  decide +kernel

theorem node3720x4010 : directEndpoint [4,4,2,1,1] [2,2,2,2,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node2696x4010 : directEndpoint [4,4,2,2] [2,2,2,2,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem node10888x16042 : directEndpoint [4,4,2,2,2] [2,2,2,2,2,1,1,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2],8),([4,2,2,2,2],-3),([4,4,2,1,1],15),([4,4,2,2],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2724x4010,node2728x4010,node3720x4010,node2696x4010,by simp⟩

theorem node9352x16042 : directEndpoint [4,4,3,3] [2,2,2,2,2,1,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem node42120x64170 : directEndpoint [4,4,3,3,2] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],-10),([4,4,2,2,2],-10),([4,4,3,3],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16042,node10888x16042,node9352x16042,by simp⟩

theorem node10824x16042 : directEndpoint [4,3,3,2,2] [2,2,2,2,2,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node14472x16042 : directEndpoint [4,4,4,1,1] [2,2,2,2,2,1,1,1,1] = (35 : ℤ) := by
  decide +kernel

theorem node10376x16042 : directEndpoint [4,4,4,2] [2,2,2,2,2,1,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem node43144x64170 : directEndpoint [4,4,4,2,2] [2,2,2,2,2,2,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2],15),([4,4,2,2,2],-10),([4,4,4,1,1],35),([4,4,4,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10824x16042,node10888x16042,node14472x16042,node10376x16042,by simp⟩

theorem node34952x64170 : directEndpoint [4,4,4,4] [2,2,2,2,2,2,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([4,4,3,3],-20),([4,4,4,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9352x16042,node10376x16042,by simp⟩

theorem node166024x256682 : directEndpoint [4,4,4,4,2] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2],0),([4,4,4,2,2],-40),([4,4,4,4],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42120x64170,node43144x64170,node34952x64170,by simp⟩

theorem node10896x16042 : directEndpoint [5,3,2,2,2] [2,2,2,2,2,1,1,1,1] = (35 : ℤ) := by
  decide +kernel

theorem node9360x16042 : directEndpoint [5,3,3,3] [2,2,2,2,2,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem node42128x64170 : directEndpoint [5,3,3,3,2] [2,2,2,2,2,2,1,1,1,1] = (-80 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],-10),([5,3,2,2,2],35),([5,3,3,3],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16042,node10896x16042,node9360x16042,by simp⟩

theorem node14864x16042 : directEndpoint [5,5,2,1,1] [2,2,2,2,2,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem node10768x16042 : directEndpoint [5,5,2,2] [2,2,2,2,2,1,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem node43536x64170 : directEndpoint [5,5,2,2,2] [2,2,2,2,2,2,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],-10),([5,3,2,2,2],35),([5,5,2,1,1],-35),([5,5,2,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x16042,node10896x16042,node14864x16042,node10768x16042,by simp⟩

theorem node12816x16042 : directEndpoint [5,5,3,1] [2,2,2,2,2,1,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node37392x64170 : directEndpoint [5,5,3,3] [2,2,2,2,2,2,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([4,4,3,3],-20),([5,3,3,3],-35),([5,5,2,2],10),([5,5,3,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9352x16042,node9360x16042,node10768x16042,node12816x16042,by simp⟩

theorem node168464x256682 : directEndpoint [5,5,3,3,2] [2,2,2,2,2,2,2,1,1,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2],0),([5,3,3,3,2],-80),([5,5,2,2,2],90),([5,5,3,3],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42120x64170,node42128x64170,node43536x64170,node37392x64170,by simp⟩

theorem node8720x16042 : directEndpoint [5,5,4] [2,2,2,2,2,1,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem node57872x64170 : directEndpoint [5,5,4,1,1] [2,2,2,2,2,2,1,1,1,1] = (-80 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],35),([5,5,2,1,1],-35),([5,5,4],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x16042,node14864x16042,node8720x16042,by simp⟩

theorem node41488x64170 : directEndpoint [5,5,4,2] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,4,2],20),([5,5,2,2],10),([5,5,4],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10376x16042,node10768x16042,node8720x16042,by simp⟩

theorem node172560x256682 : directEndpoint [5,5,4,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,2],-40),([5,5,2,2,2],90),([5,5,4,1,1],-80),([5,5,4,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43144x64170,node43536x64170,node57872x64170,node41488x64170,by simp⟩

theorem node139792x256682 : directEndpoint [5,5,4,4] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,4,4],40),([5,5,3,3],-40),([5,5,4,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node34952x64170,node37392x64170,node41488x64170,by simp⟩

theorem node664080x1026730 : directEndpoint [5,5,4,4,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2],0),([5,5,3,3,2],-210),([5,5,4,2,2],210),([5,5,4,4],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node166024x256682,node168464x256682,node172560x256682,node139792x256682,by simp⟩

theorem node6955536x8213844 : directEndpoint [5,5,4,4,2,2,1] [3,2,2,2,2,2,2,2,2,1,1,1,1] = (-420 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],0),([5,5,4,4,2],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x1026730,node664080x1026730,by simp⟩

theorem node16192x16042 : directEndpoint [7,2,1,1,1,1,1] [2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node13632x16042 : directEndpoint [7,2,2,2,1] [2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node62784x64170 : directEndpoint [7,2,2,2,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,1,1,1],0),([7,2,1,1,1,1,1],0),([7,2,2,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15696x16042,node16192x16042,node13632x16042,by simp⟩

theorem node218432x256682 : directEndpoint [7,2,2,2,2,2,1] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],0),([7,2,2,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x64170,node62784x64170,by simp⟩

theorem node53824x64170 : directEndpoint [7,3,3,2,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node250432x256682 : directEndpoint [7,3,3,2,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,1,1,1],0),([7,2,2,2,1,1,1],0),([7,3,3,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62608x64170,node62784x64170,node53824x64170,by simp⟩

theorem node873024x1026730 : directEndpoint [7,3,3,2,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,2,1],0),([7,2,2,2,2,2,1],0),([7,3,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218256x256682,node218432x256682,node250432x256682,by simp⟩

theorem node16144x16042 : directEndpoint [5,4,1,1,1,1,1] [2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node14608x16042 : directEndpoint [5,4,3,1,1] [2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node63760x64170 : directEndpoint [5,4,3,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,4,1,1,1,1,1],0),([5,4,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16144x16042,node14608x16042,by simp⟩

theorem node15424x16042 : directEndpoint [7,4,1,1,1] [2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node64576x64170 : directEndpoint [7,4,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,4,1,1,1,1,1],0),([7,2,1,1,1,1,1],0),([7,4,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16144x16042,node16192x16042,node15424x16042,by simp⟩

theorem node9280x16042 : directEndpoint [7,4,3] [2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node58432x64170 : directEndpoint [7,4,3,1,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,4,3,1,1],0),([7,4,1,1,1],0),([7,4,3],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14608x16042,node15424x16042,node9280x16042,by simp⟩

theorem node255040x256682 : directEndpoint [7,4,3,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,4,3,1,1,1,1],0),([7,4,1,1,1,1,1],0),([7,4,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63760x64170,node64576x64170,node58432x64170,by simp⟩

theorem node61504x64170 : directEndpoint [7,6,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node258112x256682 : directEndpoint [7,6,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([7,4,1,1,1,1,1],0),([7,6,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64576x64170,node61504x64170,by simp⟩

theorem node36928x64170 : directEndpoint [7,6,3] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node233536x256682 : directEndpoint [7,6,3,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([7,4,3,1,1],0),([7,6,1,1,1],0),([7,6,3],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node58432x64170,node61504x64170,node36928x64170,by simp⟩

theorem node1019968x1026730 : directEndpoint [7,6,3,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([7,4,3,1,1,1,1],0),([7,6,1,1,1,1,1],0),([7,6,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node255040x256682,node258112x256682,node233536x256682,by simp⟩

theorem node43280x64170 : directEndpoint [5,4,3,2,2] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node42048x64170 : directEndpoint [7,4,3,2] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node173120x256682 : directEndpoint [7,4,3,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,4,3,2,2],0),([7,4,3,1,1],0),([7,4,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43280x64170,node58432x64170,node42048x64170,by simp⟩

theorem node168000x256682 : directEndpoint [7,6,3,2] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node692288x1026730 : directEndpoint [7,6,3,2,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([7,4,3,2,2],0),([7,6,3,1,1],0),([7,6,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node173120x256682,node233536x256682,node168000x256682,by simp⟩

theorem node6983744x8213844 : directEndpoint [7,6,3,2,2,2,1] [3,2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,2,2,1],0),([7,3,3,2,2,2,1],0),([7,6,3,1,1,1,1],0),([7,6,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872976x1026730,node873024x1026730,node1019968x1026730,node692288x1026730,by simp⟩

theorem node5312576x8213844 : directEndpoint [7,6,4,4,2] [3,2,2,2,2,2,2,2,2,1,1,1,1] = (-420 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2],420),([7,6,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node664080x1026730,node692288x1026730,by simp⟩

theorem node55644224x65710756 : directEndpoint [7,6,4,4,2,2,1] [3,3,2,2,2,2,2,2,2,2,1,1,1,1] = (840 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,2,1],-420),([7,6,3,2,2,2,1],0),([7,6,4,4,2],-420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6955536x8213844,node6983744x8213844,node5312576x8213844,by simp⟩

theorem pass65710756 : sourceCheck [3,3,2,2,2,2,2,2,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x65710756]
  decide +kernel

#print axioms pass65710756
end
end KiwiLean.S0047.FiniteAtlas26
