import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas24Data

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas24
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node59684x65530 : directEndpoint [3,3,3,3,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4400 : ℤ) := by
  decide +kernel

theorem node15012x16382 : directEndpoint [3,3,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-3542 : ℤ) := by
  decide +kernel

theorem node15016x16382 : directEndpoint [4,2,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-3564 : ℤ) := by
  decide +kernel

theorem node16008x16382 : directEndpoint [4,4,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-4004 : ℤ) := by
  decide +kernel

theorem node10888x16382 : directEndpoint [4,4,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1650 : ℤ) := by
  decide +kernel

theorem node60040x65530 : directEndpoint [4,4,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (5632 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],-3542),([4,2,2,2,2,1,1],-3564),([4,4,2,1,1,1,1],-4004),([4,4,2,2,2],-1650)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x16382,node15016x16382,node16008x16382,node10888x16382,by simp⟩

theorem node42120x65530 : directEndpoint [4,4,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (2376 : ℤ) := by
  decide +kernel

theorem node238728x262122 : directEndpoint [4,4,3,3,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-12408 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,1,1],4400),([4,4,2,2,2,1,1],5632),([4,4,3,3,2],2376)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59684x65530,node60040x65530,node42120x65530,by simp⟩

theorem node15944x16382 : directEndpoint [4,3,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-4455 : ℤ) := by
  decide +kernel

theorem node10824x16382 : directEndpoint [4,3,3,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2673 : ℤ) := by
  decide +kernel

theorem node59976x65530 : directEndpoint [4,3,3,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (10692 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,1,1],-3564),([4,3,3,1,1,1,1],-4455),([4,3,3,2,2],-2673)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15016x16382,node15944x16382,node10824x16382,by simp⟩

theorem node14472x16382 : directEndpoint [4,4,4,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-165 : ℤ) := by
  decide +kernel

theorem node63624x65530 : directEndpoint [4,4,4,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (616 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],-4455),([4,4,2,1,1,1,1],-4004),([4,4,4,1,1],-165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x16382,node16008x16382,node14472x16382,by simp⟩

theorem node10376x16382 : directEndpoint [4,4,4,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (132 : ℤ) := by
  decide +kernel

theorem node43144x65530 : directEndpoint [4,4,4,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1320 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2],-2673),([4,4,2,2,2],-1650),([4,4,4,1,1],-165),([4,4,4,2],132)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10824x16382,node10888x16382,node14472x16382,node10376x16382,by simp⟩

theorem node239752x262122 : directEndpoint [4,4,4,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-6996 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,1,1],10692),([4,4,2,2,2,1,1],5632),([4,4,4,1,1,1,1],616),([4,4,4,2,2],1320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59976x65530,node60040x65530,node63624x65530,node43144x65530,by simp⟩

theorem node34952x65530 : directEndpoint [4,4,4,4] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (264 : ℤ) := by
  decide +kernel

theorem node166024x262122 : directEndpoint [4,4,4,4,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-792 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2],2376),([4,4,4,2,2],1320),([4,4,4,4],264)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42120x65530,node43144x65530,node34952x65530,by simp⟩

theorem node952456x1048490 : directEndpoint [4,4,4,4,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (6204 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,1,1],-12408),([4,4,4,2,2,1,1],-6996),([4,4,4,4,2],-792)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238728x262122,node239752x262122,node166024x262122,by simp⟩

theorem node16016x16382 : directEndpoint [5,3,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-5775 : ℤ) := by
  decide +kernel

theorem node10896x16382 : directEndpoint [5,3,2,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1925 : ℤ) := by
  decide +kernel

theorem node60048x65530 : directEndpoint [5,3,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4158 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],-3542),([5,3,2,1,1,1,1],-5775),([5,3,2,2,2],-1925)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x16382,node16016x16382,node10896x16382,by simp⟩

theorem node42128x65530 : directEndpoint [5,3,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  decide +kernel

theorem node238736x262122 : directEndpoint [5,3,3,3,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-990 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,1,1],4400),([5,3,2,2,2,1,1],4158),([5,3,3,3,2],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59684x65530,node60048x65530,node42128x65530,by simp⟩

theorem node14864x16382 : directEndpoint [5,5,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (1925 : ℤ) := by
  decide +kernel

theorem node64016x65530 : directEndpoint [5,5,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-3696 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1],-4004),([5,3,2,1,1,1,1],-5775),([5,5,2,1,1],1925)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16008x16382,node16016x16382,node14864x16382,by simp⟩

theorem node10768x16382 : directEndpoint [5,5,2,2] [2,1,1,1,1,1,1,1,1,1,1,1,1] = (1650 : ℤ) := by
  decide +kernel

theorem node43536x65530 : directEndpoint [5,5,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-550 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],-1650),([5,3,2,2,2],-1925),([5,5,2,1,1],1925),([5,5,2,2],1650)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x16382,node10896x16382,node14864x16382,node10768x16382,by simp⟩

theorem node240144x262122 : directEndpoint [5,5,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (2772 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,1,1],5632),([5,3,2,2,2,1,1],4158),([5,5,2,1,1,1,1],-3696),([5,5,2,2,2],-550)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60040x65530,node60048x65530,node64016x65530,node43536x65530,by simp⟩

theorem node37392x65530 : directEndpoint [5,5,3,3] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1320 : ℤ) := by
  decide +kernel

theorem node168464x262122 : directEndpoint [5,5,3,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (726 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2],2376),([5,3,3,3,2],1232),([5,5,2,2,2],-550),([5,5,3,3],1320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42120x65530,node42128x65530,node43536x65530,node37392x65530,by simp⟩

theorem node954896x1048490 : directEndpoint [5,5,3,3,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (7920 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,1,1],-12408),([5,3,3,3,2,1,1],-990),([5,5,2,2,2,1,1],2772),([5,5,3,3,2],726)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238728x262122,node238736x262122,node240144x262122,node168464x262122,by simp⟩

theorem node57872x65530 : directEndpoint [5,5,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  decide +kernel

theorem node254480x262122 : directEndpoint [5,5,4,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-5544 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1],616),([5,5,2,1,1,1,1],-3696),([5,5,4,1,1],1232)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63624x65530,node64016x65530,node57872x65530,by simp⟩

theorem node41488x65530 : directEndpoint [5,5,4,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (2376 : ℤ) := by
  decide +kernel

theorem node172560x262122 : directEndpoint [5,5,4,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-726 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,2],1320),([5,5,2,2,2],-550),([5,5,4,1,1],1232),([5,5,4,2],2376)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43144x65530,node43536x65530,node57872x65530,node41488x65530,by simp⟩

theorem node958992x1048490 : directEndpoint [5,5,4,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (16038 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,2,1,1],-6996),([5,5,2,2,2,1,1],2772),([5,5,4,1,1,1,1],-5544),([5,5,4,2,2],-726)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239752x262122,node240144x262122,node254480x262122,node172560x262122,by simp⟩

theorem node139792x262122 : directEndpoint [5,5,4,4] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (792 : ℤ) := by
  refine certified_endpoint [([4,4,4,4],264),([5,5,3,3],1320),([5,5,4,2],2376)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node34952x65530,node37392x65530,node41488x65530,by simp⟩

theorem node664080x1048490 : directEndpoint [5,5,4,4,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (132 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2],-792),([5,5,3,3,2],726),([5,5,4,2,2],-726),([5,5,4,4],792)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node166024x262122,node168464x262122,node172560x262122,node139792x262122,by simp⟩

theorem node3809808x4193962 : directEndpoint [5,5,4,4,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (1782 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2,1,1],6204),([5,5,3,3,2,1,1],7920),([5,5,4,2,2,1,1],16038),([5,5,4,4,2],132)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node952456x1048490,node954896x1048490,node958992x1048490,node664080x1048490,by simp⟩

theorem node64064x65530 : directEndpoint [7,3,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-11550 : ℤ) := by
  decide +kernel

theorem node43584x65530 : directEndpoint [7,3,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-3696 : ℤ) := by
  decide +kernel

theorem node240192x262122 : directEndpoint [7,3,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (19404 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,1,1],4158),([7,3,2,1,1,1,1],-11550),([7,3,2,2,2],-3696)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60048x65530,node64064x65530,node43584x65530,by simp⟩

theorem node37440x65530 : directEndpoint [7,3,3,3] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (616 : ℤ) := by
  decide +kernel

theorem node168512x262122 : directEndpoint [7,3,3,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (5544 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],1232),([7,3,2,2,2],-3696),([7,3,3,3],616)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65530,node43584x65530,node37440x65530,by simp⟩

theorem node954944x1048490 : directEndpoint [7,3,3,3,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-25938 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1],-990),([7,3,2,2,2,1,1],19404),([7,3,3,3,2],5544)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238736x262122,node240192x262122,node168512x262122,by simp⟩

theorem node59456x65530 : directEndpoint [7,5,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4158 : ℤ) := by
  decide +kernel

theorem node256064x262122 : directEndpoint [7,5,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-19404 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1],-3696),([7,3,2,1,1,1,1],-11550),([7,5,2,1,1],4158)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64016x65530,node64064x65530,node59456x65530,by simp⟩

theorem node43072x65530 : directEndpoint [7,5,2,2] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (5632 : ℤ) := by
  decide +kernel

theorem node174144x262122 : directEndpoint [7,5,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-2772 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],-550),([7,3,2,2,2],-3696),([7,5,2,1,1],4158),([7,5,2,2],5632)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x65530,node43584x65530,node59456x65530,node43072x65530,by simp⟩

theorem node960576x1048490 : directEndpoint [7,5,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (44352 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,1,1],2772),([7,3,2,2,2,1,1],19404),([7,5,2,1,1,1,1],-19404),([7,5,2,2,2],-2772)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240144x262122,node240192x262122,node256064x262122,node174144x262122,by simp⟩

theorem node51264x65530 : directEndpoint [7,5,3,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (10692 : ℤ) := by
  decide +kernel

theorem node149568x262122 : directEndpoint [7,5,3,3] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (6996 : ℤ) := by
  refine certified_endpoint [([5,5,3,3],1320),([7,3,3,3],616),([7,5,2,2],5632),([7,5,3,1],10692)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node37392x65530,node37440x65530,node43072x65530,node51264x65530,by simp⟩

theorem node673856x1048490 : directEndpoint [7,5,3,3,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (16038 : ℤ) := by
  refine certified_endpoint [([5,5,3,3,2],726),([7,3,3,3,2],5544),([7,5,2,2,2],-2772),([7,5,3,3],6996)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node168464x262122,node168512x262122,node174144x262122,node149568x262122,by simp⟩

theorem node3819584x4193962 : directEndpoint [7,5,3,3,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-78408 : ℤ) := by
  refine certified_endpoint [([5,5,3,3,2,1,1],7920),([7,3,3,3,2,1,1],-25938),([7,5,2,2,2,1,1],44352),([7,5,3,3,2],16038)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node954896x1048490,node954944x1048490,node960576x1048490,node673856x1048490,by simp⟩

theorem node34880x65530 : directEndpoint [7,5,4] [2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (4400 : ℤ) := by
  decide +kernel

theorem node231488x262122 : directEndpoint [7,5,4,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (990 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],1232),([7,5,2,1,1],4158),([7,5,4],4400)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65530,node59456x65530,node34880x65530,by simp⟩

theorem node1017920x1048490 : directEndpoint [7,5,4,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-25938 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1],-5544),([7,5,2,1,1,1,1],-19404),([7,5,4,1,1],990)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node254480x262122,node256064x262122,node231488x262122,by simp⟩

theorem node165952x262122 : directEndpoint [7,5,4,2] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (12408 : ℤ) := by
  refine certified_endpoint [([5,5,4,2],2376),([7,5,2,2],5632),([7,5,4],4400)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node41488x65530,node43072x65530,node34880x65530,by simp⟩

theorem node690240x1048490 : directEndpoint [7,5,4,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (7920 : ℤ) := by
  refine certified_endpoint [([5,5,4,2,2],-726),([7,5,2,2,2],-2772),([7,5,4,1,1],990),([7,5,4,2],12408)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node172560x262122,node174144x262122,node231488x262122,node165952x262122,by simp⟩

theorem node3835968x4193962 : directEndpoint [7,5,4,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (78408 : ℤ) := by
  refine certified_endpoint [([5,5,4,2,2,1,1],16038),([7,5,2,2,2,1,1],44352),([7,5,4,1,1,1,1],-25938),([7,5,4,2,2],7920)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node958992x1048490,node960576x1048490,node1017920x1048490,node690240x1048490,by simp⟩

theorem node559168x1048490 : directEndpoint [7,5,4,4] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (6204 : ℤ) := by
  refine certified_endpoint [([5,5,4,4],792),([7,5,3,3],6996),([7,5,4,2],12408)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node139792x262122,node149568x262122,node165952x262122,by simp⟩

theorem node2656320x4193962 : directEndpoint [7,5,4,4,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (-1782 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2],132),([7,5,3,3,2],16038),([7,5,4,2,2],7920),([7,5,4,4],6204)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node664080x1048490,node673856x1048490,node690240x1048490,node559168x1048490,by simp⟩

theorem node15239232x16775850 : directEndpoint [7,5,4,4,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = (160380 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,1,1],1782),([7,5,3,3,2,1,1],-78408),([7,5,4,2,2,1,1],78408),([7,5,4,4,2],-1782)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3809808x4193962,node3819584x4193962,node3835968x4193962,node2656320x4193962,by simp⟩

theorem pass16775850 : sourceCheck [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node15239232x16775850]
  decide +kernel

#print axioms pass16775850
end
end KiwiLean.S0047.FiniteAtlas24
