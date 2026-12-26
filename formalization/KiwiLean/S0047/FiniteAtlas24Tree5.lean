import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas24Data
import KiwiLean.S0047.FiniteAtlas24Tree4

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas24
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node3754x4094 : directEndpoint [2,2,2,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-117 : ℤ) := by
  decide +kernel

theorem node4004x4094 : directEndpoint [3,3,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-525 : ℤ) := by
  decide +kernel

theorem node2724x4094 : directEndpoint [3,3,2,2,2] [2,1,1,1,1,1,1,1,1,1,1] = (-240 : ℤ) := by
  decide +kernel

theorem node15012x16378 : directEndpoint [3,3,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (882 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1],-117),([3,3,2,1,1,1,1],-525),([3,3,2,2,2],-240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3754x4094,node4004x4094,node2724x4094,by simp⟩

theorem node10532x16378 : directEndpoint [3,3,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (198 : ℤ) := by
  decide +kernel

theorem node59684x65514 : directEndpoint [3,3,3,3,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1080 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],882),([3,3,3,3,2],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x16378,node10532x16378,by simp⟩

theorem node4008x4094 : directEndpoint [4,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-576 : ℤ) := by
  decide +kernel

theorem node2728x4094 : directEndpoint [4,2,2,2,2] [2,1,1,1,1,1,1,1,1,1,1] = (-225 : ℤ) := by
  decide +kernel

theorem node15016x16378 : directEndpoint [4,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (684 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1],-117),([4,2,2,1,1,1,1],-576),([4,2,2,2,2],-225)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3754x4094,node4008x4094,node2728x4094,by simp⟩

theorem node3720x4094 : directEndpoint [4,4,2,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-135 : ℤ) := by
  decide +kernel

theorem node16008x16378 : directEndpoint [4,4,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1],-525),([4,2,2,1,1,1,1],-576),([4,4,2,1,1],-135)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4004x4094,node4008x4094,node3720x4094,by simp⟩

theorem node2696x4094 : directEndpoint [4,4,2,2] [2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node10888x16378 : directEndpoint [4,4,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (150 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2],-240),([4,2,2,2,2],-225),([4,4,2,1,1],-135),([4,4,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2724x4094,node2728x4094,node3720x4094,node2696x4094,by simp⟩

theorem node60040x65514 : directEndpoint [4,4,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-432 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],882),([4,2,2,2,2,1,1],684),([4,4,2,1,1,1,1],84),([4,4,2,2,2],150)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x16378,node15016x16378,node16008x16378,node10888x16378,by simp⟩

theorem node9352x16378 : directEndpoint [4,4,3,3] [2,2,1,1,1,1,1,1,1,1,1,1] = (132 : ℤ) := by
  decide +kernel

theorem node42120x65514 : directEndpoint [4,4,3,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-216 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],198),([4,4,2,2,2],150),([4,4,3,3],132)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16378,node10888x16378,node9352x16378,by simp⟩

theorem node238728x262058 : directEndpoint [4,4,3,3,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1728 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,1,1],-1080),([4,4,2,2,2,1,1],-432),([4,4,3,3,2],-216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59684x65514,node60040x65514,node42120x65514,by simp⟩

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

theorem node59976x65514 : directEndpoint [4,3,3,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1458 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,1,1],684),([4,3,3,1,1,1,1],387),([4,3,3,2,2],387)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15016x16378,node15944x16378,node10824x16378,by simp⟩

theorem node14472x16378 : directEndpoint [4,4,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (75 : ℤ) := by
  decide +kernel

theorem node63624x65514 : directEndpoint [4,4,4,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-378 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],387),([4,4,2,1,1,1,1],84),([4,4,4,1,1],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x16378,node16008x16378,node14472x16378,by simp⟩

theorem node10376x16378 : directEndpoint [4,4,4,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (132 : ℤ) := by
  decide +kernel

theorem node43144x65514 : directEndpoint [4,4,4,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-180 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2],387),([4,4,2,2,2],150),([4,4,4,1,1],75),([4,4,4,2],132)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10824x16378,node10888x16378,node14472x16378,node10376x16378,by simp⟩

theorem node239752x262058 : directEndpoint [4,4,4,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1584 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,1,1],-1458),([4,4,2,2,2,1,1],-432),([4,4,4,1,1,1,1],-378),([4,4,4,2,2],-180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59976x65514,node60040x65514,node63624x65514,node43144x65514,by simp⟩

theorem node34952x65514 : directEndpoint [4,4,4,4] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,3,3],132),([4,4,4,2],132)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9352x16378,node10376x16378,by simp⟩

theorem node166024x262058 : directEndpoint [4,4,4,4,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2],-216),([4,4,4,2,2],-180),([4,4,4,4],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42120x65514,node43144x65514,node34952x65514,by simp⟩

theorem node952456x1048234 : directEndpoint [4,4,4,4,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-180 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,1,1],1728),([4,4,4,2,2,1,1],1584),([4,4,4,4,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238728x262058,node239752x262058,node166024x262058,by simp⟩

theorem node16016x16378 : directEndpoint [5,3,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-525 : ℤ) := by
  decide +kernel

theorem node10896x16378 : directEndpoint [5,3,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (-105 : ℤ) := by
  decide +kernel

theorem node60048x65514 : directEndpoint [5,3,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (1512 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],882),([5,3,2,1,1,1,1],-525),([5,3,2,2,2],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x16378,node16016x16378,node10896x16378,by simp⟩

theorem node9360x16378 : directEndpoint [5,3,3,3] [2,2,1,1,1,1,1,1,1,1,1,1] = (75 : ℤ) := by
  decide +kernel

theorem node42128x65514 : directEndpoint [5,3,3,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (378 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],198),([5,3,2,2,2],-105),([5,3,3,3],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16378,node10896x16378,node9360x16378,by simp⟩

theorem node238736x262058 : directEndpoint [5,3,3,3,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-2970 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,1,1],-1080),([5,3,2,2,2,1,1],1512),([5,3,3,3,2],378)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59684x65514,node60048x65514,node42128x65514,by simp⟩

theorem node14912x16378 : directEndpoint [7,3,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-525 : ℤ) := by
  decide +kernel

theorem node64064x65514 : directEndpoint [7,3,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1],-525),([7,3,2,1,1],-525)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16016x16378,node14912x16378,by simp⟩

theorem node10816x16378 : directEndpoint [7,3,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (84 : ℤ) := by
  decide +kernel

theorem node43584x65514 : directEndpoint [7,3,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (504 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],-105),([7,3,2,1,1],-525),([7,3,2,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x16378,node14912x16378,node10816x16378,by simp⟩

theorem node240192x262058 : directEndpoint [7,3,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1008 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,1,1],1512),([7,3,2,1,1,1,1],0),([7,3,2,2,2],504)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60048x65514,node64064x65514,node43584x65514,by simp⟩

theorem node12864x16378 : directEndpoint [7,3,3,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (387 : ℤ) := by
  decide +kernel

theorem node37440x65514 : directEndpoint [7,3,3,3] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (378 : ℤ) := by
  refine certified_endpoint [([5,3,3,3],75),([7,3,2,2],84),([7,3,3,1],387)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9360x16378,node10816x16378,node12864x16378,by simp⟩

theorem node168512x262058 : directEndpoint [7,3,3,3,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],378),([7,3,2,2,2],504),([7,3,3,3],378)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65514,node43584x65514,node37440x65514,by simp⟩

theorem node954944x1048234 : directEndpoint [7,3,3,3,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-4230 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1],-2970),([7,3,2,2,2,1,1],1008),([7,3,3,3,2],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238736x262058,node240192x262058,node168512x262058,by simp⟩

theorem node14864x16378 : directEndpoint [5,5,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-105 : ℤ) := by
  decide +kernel

theorem node64016x65514 : directEndpoint [5,5,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-504 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1],84),([5,3,2,1,1,1,1],-525),([5,5,2,1,1],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16008x16378,node16016x16378,node14864x16378,by simp⟩

theorem node8720x16378 : directEndpoint [5,5,4] [2,2,1,1,1,1,1,1,1,1,1,1] = (198 : ℤ) := by
  decide +kernel

theorem node57872x65514 : directEndpoint [5,5,4,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-378 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],75),([5,5,2,1,1],-105),([5,5,4],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x16378,node14864x16378,node8720x16378,by simp⟩

theorem node254480x262058 : directEndpoint [5,5,4,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1],-378),([5,5,2,1,1,1,1],-504),([5,5,4,1,1],-378)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63624x65514,node64016x65514,node57872x65514,by simp⟩

theorem node10304x16378 : directEndpoint [7,5,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (882 : ℤ) := by
  decide +kernel

theorem node59456x65514 : directEndpoint [7,5,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1512 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1],-105),([7,3,2,1,1],-525),([7,5,2],882)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14864x16378,node14912x16378,node10304x16378,by simp⟩

theorem node256064x262058 : directEndpoint [7,5,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1008 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1],-504),([7,3,2,1,1,1,1],0),([7,5,2,1,1],-1512)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64016x65514,node64064x65514,node59456x65514,by simp⟩

theorem node34880x65514 : directEndpoint [7,5,4] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (1080 : ℤ) := by
  decide +kernel

theorem node231488x262058 : directEndpoint [7,5,4,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-2970 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],-378),([7,5,2,1,1],-1512),([7,5,4],1080)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65514,node59456x65514,node34880x65514,by simp⟩

theorem node1017920x1048234 : directEndpoint [7,5,4,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (4230 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1],252),([7,5,2,1,1,1,1],1008),([7,5,4,1,1],-2970)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node254480x262058,node256064x262058,node231488x262058,by simp⟩

theorem node10768x16378 : directEndpoint [5,5,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (150 : ℤ) := by
  decide +kernel

theorem node12816x16378 : directEndpoint [5,5,3,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (387 : ℤ) := by
  decide +kernel

theorem node37392x65514 : directEndpoint [5,5,3,3] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([4,4,3,3],132),([5,3,3,3],75),([5,5,2,2],150),([5,5,3,1],387)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9352x16378,node9360x16378,node10768x16378,node12816x16378,by simp⟩

theorem node41488x65514 : directEndpoint [5,5,4,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (216 : ℤ) := by
  refine certified_endpoint [([4,4,4,2],132),([5,5,2,2],150),([5,5,4],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10376x16378,node10768x16378,node8720x16378,by simp⟩

theorem node139792x262058 : directEndpoint [5,5,4,4] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([4,4,4,4],0),([5,5,3,3],180),([5,5,4,2],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node34952x65514,node37392x65514,node41488x65514,by simp⟩

theorem node14400x16378 : directEndpoint [7,5,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (684 : ℤ) := by
  decide +kernel

theorem node43072x65514 : directEndpoint [7,5,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (432 : ℤ) := by
  refine certified_endpoint [([5,5,2,2],150),([7,3,2,2],84),([7,5,1,1],684),([7,5,2],882)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10768x16378,node10816x16378,node14400x16378,node10304x16378,by simp⟩

theorem node51264x65514 : directEndpoint [7,5,3,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (1458 : ℤ) := by
  refine certified_endpoint [([5,5,3,1],387),([7,3,3,1],387),([7,5,1,1],684)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12816x16378,node12864x16378,node14400x16378,by simp⟩

theorem node149568x262058 : directEndpoint [7,5,3,3] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1584 : ℤ) := by
  refine certified_endpoint [([5,5,3,3],180),([7,3,3,3],378),([7,5,2,2],432),([7,5,3,1],1458)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node37392x65514,node37440x65514,node43072x65514,node51264x65514,by simp⟩

theorem node165952x262058 : directEndpoint [7,5,4,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1728 : ℤ) := by
  refine certified_endpoint [([5,5,4,2],216),([7,5,2,2],432),([7,5,4],1080)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node41488x65514,node43072x65514,node34880x65514,by simp⟩

theorem node559168x1048234 : directEndpoint [7,5,4,4] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([5,5,4,4],36),([7,5,3,3],1584),([7,5,4,2],1728)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node139792x262058,node149568x262058,node165952x262058,by simp⟩

theorem node15239232x16771752 : directEndpoint [7,5,4,4,2,1,1] [4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-8100 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2,1,1],-180),([7,3,3,3,2,1,1],-4230),([7,5,4,1,1,1,1],4230),([7,5,4,4],180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node952456x1048234,node954944x1048234,node1017920x1048234,node559168x1048234,by simp⟩

theorem pass16771752 : sourceCheck [4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node15239232x16771752]
  decide +kernel

theorem node3754x4074 : directEndpoint [2,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1] = (-21 : ℤ) := by
  decide +kernel

theorem node4004x4074 : directEndpoint [3,3,2,1,1,1,1] [2,2,2,1,1,1,1,1,1] = (-25 : ℤ) := by
  decide +kernel

theorem node2724x4074 : directEndpoint [3,3,2,2,2] [2,2,2,1,1,1,1,1,1] = (-8 : ℤ) := by
  decide +kernel

theorem node15012x16298 : directEndpoint [3,3,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1] = (54 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1],-21),([3,3,2,1,1,1,1],-25),([3,3,2,2,2],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3754x4074,node4004x4074,node2724x4074,by simp⟩

theorem node10532x16298 : directEndpoint [3,3,3,3,2] [2,2,2,2,1,1,1,1,1,1] = (6 : ℤ) := by
  decide +kernel

theorem node59684x65194 : directEndpoint [3,3,3,3,2,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],54),([3,3,3,3,2],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x16298,node10532x16298,by simp⟩

theorem node4008x4074 : directEndpoint [4,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem node2728x4074 : directEndpoint [4,2,2,2,2] [2,2,2,1,1,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node15016x16298 : directEndpoint [4,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1],-21),([4,2,2,1,1,1,1],24),([4,2,2,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3754x4074,node4008x4074,node2728x4074,by simp⟩

theorem node3720x4074 : directEndpoint [4,4,2,1,1] [2,2,2,1,1,1,1,1,1] = (-27 : ℤ) := by
  decide +kernel

theorem node16008x16298 : directEndpoint [4,4,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (76 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1],-25),([4,2,2,1,1,1,1],24),([4,4,2,1,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4004x4074,node4008x4074,node3720x4074,by simp⟩

theorem node2696x4074 : directEndpoint [4,4,2,2] [2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node10888x16298 : directEndpoint [4,4,2,2,2] [2,2,2,2,1,1,1,1,1,1] = (50 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2],-8),([4,2,2,2,2],15),([4,4,2,1,1],-27),([4,4,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2724x4074,node2728x4074,node3720x4074,node2696x4074,by simp⟩

theorem node60040x65194 : directEndpoint [4,4,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],54),([4,2,2,2,2,1,1],-60),([4,4,2,1,1,1,1],76),([4,4,2,2,2],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x16298,node15016x16298,node16008x16298,node10888x16298,by simp⟩

theorem node9352x16298 : directEndpoint [4,4,3,3] [2,2,2,2,1,1,1,1,1,1] = (-4 : ℤ) := by
  decide +kernel

theorem node42120x65194 : directEndpoint [4,4,3,3,2] [2,2,2,2,2,1,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],6),([4,4,2,2,2],50),([4,4,3,3],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16298,node10888x16298,node9352x16298,by simp⟩

theorem node238728x260778 : directEndpoint [4,4,3,3,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (360 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,1,1],-60),([4,4,2,2,2,1,1],-240),([4,4,3,3,2],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59684x65194,node60040x65194,node42120x65194,by simp⟩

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

theorem node59976x65194 : directEndpoint [4,3,3,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (54 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,1,1],-60),([4,3,3,1,1,1,1],3),([4,3,3,2,2],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15016x16298,node15944x16298,node10824x16298,by simp⟩

theorem node14472x16298 : directEndpoint [4,4,4,1,1] [2,2,2,2,1,1,1,1,1,1] = (-17 : ℤ) := by
  decide +kernel

theorem node63624x65194 : directEndpoint [4,4,4,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],3),([4,4,2,1,1,1,1],76),([4,4,4,1,1],-17)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x16298,node16008x16298,node14472x16298,by simp⟩

theorem node10376x16298 : directEndpoint [4,4,4,2] [2,2,2,2,1,1,1,1,1,1] = (-4 : ℤ) := by
  decide +kernel

theorem node43144x65194 : directEndpoint [4,4,4,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2],3),([4,4,2,2,2],50),([4,4,4,1,1],-17),([4,4,4,2],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10824x16298,node10888x16298,node14472x16298,node10376x16298,by simp⟩

theorem node239752x260778 : directEndpoint [4,4,4,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-444 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,1,1],54),([4,4,2,2,2,1,1],-240),([4,4,4,1,1,1,1],90),([4,4,4,2,2],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59976x65194,node60040x65194,node63624x65194,node43144x65194,by simp⟩

theorem node34952x65194 : directEndpoint [4,4,4,4] [2,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,3,3],-4),([4,4,4,2],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9352x16298,node10376x16298,by simp⟩

theorem node166024x260778 : directEndpoint [4,4,4,4,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2],-60),([4,4,4,2,2],60),([4,4,4,4],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42120x65194,node43144x65194,node34952x65194,by simp⟩

theorem node952456x1043114 : directEndpoint [4,4,4,4,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-924 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,1,1],360),([4,4,4,2,2,1,1],-444),([4,4,4,4,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238728x260778,node239752x260778,node166024x260778,by simp⟩

theorem node16016x16298 : directEndpoint [5,3,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (-25 : ℤ) := by
  decide +kernel

theorem node10896x16298 : directEndpoint [5,3,2,2,2] [2,2,2,2,1,1,1,1,1,1] = (19 : ℤ) := by
  decide +kernel

theorem node60048x65194 : directEndpoint [5,3,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],54),([5,3,2,1,1,1,1],-25),([5,3,2,2,2],19)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x16298,node16016x16298,node10896x16298,by simp⟩

theorem node9360x16298 : directEndpoint [5,3,3,3] [2,2,2,2,1,1,1,1,1,1] = (-17 : ℤ) := by
  decide +kernel

theorem node42128x65194 : directEndpoint [5,3,3,3,2] [2,2,2,2,2,1,1,1,1,1,1] = (-30 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],6),([5,3,2,2,2],19),([5,3,3,3],-17)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16298,node10896x16298,node9360x16298,by simp⟩

theorem node238736x260778 : directEndpoint [5,3,3,3,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,1,1],-60),([5,3,2,2,2,1,1],60),([5,3,3,3,2],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59684x65194,node60048x65194,node42128x65194,by simp⟩

theorem node14912x16298 : directEndpoint [7,3,2,1,1] [2,2,2,2,1,1,1,1,1,1] = (-25 : ℤ) := by
  decide +kernel

theorem node64064x65194 : directEndpoint [7,3,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1],-25),([7,3,2,1,1],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16016x16298,node14912x16298,by simp⟩

theorem node10816x16298 : directEndpoint [7,3,2,2] [2,2,2,2,1,1,1,1,1,1] = (76 : ℤ) := by
  decide +kernel

theorem node43584x65194 : directEndpoint [7,3,2,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],19),([7,3,2,1,1],-25),([7,3,2,2],76)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x16298,node14912x16298,node10816x16298,by simp⟩

theorem node240192x260778 : directEndpoint [7,3,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,1,1],60),([7,3,2,1,1,1,1],0),([7,3,2,2,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60048x65194,node64064x65194,node43584x65194,by simp⟩

theorem node12864x16298 : directEndpoint [7,3,3,1] [2,2,2,2,1,1,1,1,1,1] = (3 : ℤ) := by
  decide +kernel

theorem node37440x65194 : directEndpoint [7,3,3,3] [2,2,2,2,2,1,1,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([5,3,3,3],-17),([7,3,2,2],76),([7,3,3,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9360x16298,node10816x16298,node12864x16298,by simp⟩

theorem node168512x260778 : directEndpoint [7,3,3,3,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-30),([7,3,2,2,2],120),([7,3,3,3],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65194,node43584x65194,node37440x65194,by simp⟩

theorem node954944x1043114 : directEndpoint [7,3,3,3,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1],-90),([7,3,2,2,2,1,1],-60),([7,3,3,3,2],-240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238736x260778,node240192x260778,node168512x260778,by simp⟩

theorem node14864x16298 : directEndpoint [5,5,2,1,1] [2,2,2,2,1,1,1,1,1,1] = (19 : ℤ) := by
  decide +kernel

theorem node64016x65194 : directEndpoint [5,5,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1],76),([5,3,2,1,1,1,1],-25),([5,5,2,1,1],19)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16008x16298,node16016x16298,node14864x16298,by simp⟩

theorem node8720x16298 : directEndpoint [5,5,4] [2,2,2,2,1,1,1,1,1,1] = (6 : ℤ) := by
  decide +kernel

theorem node57872x65194 : directEndpoint [5,5,4,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],-17),([5,5,2,1,1],19),([5,5,4],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x16298,node14864x16298,node8720x16298,by simp⟩

theorem node254480x260778 : directEndpoint [5,5,4,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1],90),([5,5,2,1,1,1,1],-120),([5,5,4,1,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63624x65194,node64016x65194,node57872x65194,by simp⟩

theorem node10304x16298 : directEndpoint [7,5,2] [2,2,2,2,1,1,1,1,1,1] = (54 : ℤ) := by
  decide +kernel

theorem node59456x65194 : directEndpoint [7,5,2,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1],19),([7,3,2,1,1],-25),([7,5,2],54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14864x16298,node14912x16298,node10304x16298,by simp⟩

theorem node256064x260778 : directEndpoint [7,5,2,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1],-120),([7,3,2,1,1,1,1],0),([7,5,2,1,1],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64016x65194,node64064x65194,node59456x65194,by simp⟩

theorem node34880x65194 : directEndpoint [7,5,4] [2,2,2,2,2,1,1,1,1,1,1] = (60 : ℤ) := by
  decide +kernel

theorem node231488x260778 : directEndpoint [7,5,4,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],30),([7,5,2,1,1],-60),([7,5,4],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65194,node59456x65194,node34880x65194,by simp⟩

theorem node1017920x1043114 : directEndpoint [7,5,4,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1],-240),([7,5,2,1,1,1,1],-60),([7,5,4,1,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node254480x260778,node256064x260778,node231488x260778,by simp⟩

theorem node10768x16298 : directEndpoint [5,5,2,2] [2,2,2,2,1,1,1,1,1,1] = (50 : ℤ) := by
  decide +kernel

theorem node12816x16298 : directEndpoint [5,5,3,1] [2,2,2,2,1,1,1,1,1,1] = (3 : ℤ) := by
  decide +kernel

theorem node37392x65194 : directEndpoint [5,5,3,3] [2,2,2,2,2,1,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([4,4,3,3],-4),([5,3,3,3],-17),([5,5,2,2],50),([5,5,3,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9352x16298,node9360x16298,node10768x16298,node12816x16298,by simp⟩

theorem node41488x65194 : directEndpoint [5,5,4,2] [2,2,2,2,2,1,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([4,4,4,2],-4),([5,5,2,2],50),([5,5,4],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10376x16298,node10768x16298,node8720x16298,by simp⟩

theorem node139792x260778 : directEndpoint [5,5,4,4] [2,2,2,2,2,2,1,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([4,4,4,4],0),([5,5,3,3],-60),([5,5,4,2],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node34952x65194,node37392x65194,node41488x65194,by simp⟩

theorem node14400x16298 : directEndpoint [7,5,1,1] [2,2,2,2,1,1,1,1,1,1] = (-60 : ℤ) := by
  decide +kernel

theorem node43072x65194 : directEndpoint [7,5,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (240 : ℤ) := by
  refine certified_endpoint [([5,5,2,2],50),([7,3,2,2],76),([7,5,1,1],-60),([7,5,2],54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10768x16298,node10816x16298,node14400x16298,node10304x16298,by simp⟩

theorem node51264x65194 : directEndpoint [7,5,3,1] [2,2,2,2,2,1,1,1,1,1,1] = (-54 : ℤ) := by
  refine certified_endpoint [([5,5,3,1],3),([7,3,3,1],3),([7,5,1,1],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12816x16298,node12864x16298,node14400x16298,by simp⟩

theorem node149568x260778 : directEndpoint [7,5,3,3] [2,2,2,2,2,2,1,1,1,1,1,1] = (-444 : ℤ) := by
  refine certified_endpoint [([5,5,3,3],-60),([7,3,3,3],-90),([7,5,2,2],240),([7,5,3,1],-54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node37392x65194,node37440x65194,node43072x65194,node51264x65194,by simp⟩

theorem node165952x260778 : directEndpoint [7,5,4,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (360 : ℤ) := by
  refine certified_endpoint [([5,5,4,2],60),([7,5,2,2],240),([7,5,4],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node41488x65194,node43072x65194,node34880x65194,by simp⟩

theorem node559168x1043114 : directEndpoint [7,5,4,4] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (924 : ℤ) := by
  refine certified_endpoint [([5,5,4,4],120),([7,5,3,3],-444),([7,5,4,2],360)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node139792x260778,node149568x260778,node165952x260778,by simp⟩

theorem node15239232x16689832 : directEndpoint [7,5,4,4,2,1,1] [4,2,2,2,2,2,2,2,1,1,1,1,1,1] = (2268 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2,1,1],-924),([7,3,3,3,2,1,1],210),([7,5,4,1,1,1,1],-210),([7,5,4,4],924)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node952456x1043114,node954944x1043114,node1017920x1043114,node559168x1043114,by simp⟩

theorem pass16689832 : sourceCheck [4,2,2,2,2,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node15239232x16689832]
  decide +kernel

theorem node3754x3754 : directEndpoint [2,2,2,2,2,1,1] [2,2,2,2,2,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem node4004x3754 : directEndpoint [3,3,2,1,1,1,1] [2,2,2,2,2,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem node2724x3754 : directEndpoint [3,3,2,2,2] [2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node15012x15018 : directEndpoint [3,3,2,2,2,1,1] [2,2,2,2,2,2,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1],-5),([3,3,2,1,1,1,1],-5),([3,3,2,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3754x3754,node4004x3754,node2724x3754,by simp⟩

theorem node10532x15018 : directEndpoint [3,3,3,3,2] [2,2,2,2,2,2,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem node59684x60074 : directEndpoint [3,3,3,3,2,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],10),([3,3,3,3,2],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x15018,node10532x15018,by simp⟩

theorem node4008x3754 : directEndpoint [4,2,2,1,1,1,1] [2,2,2,2,2,1,1] = (16 : ℤ) := by
  decide +kernel

theorem node2728x3754 : directEndpoint [4,2,2,2,2] [2,2,2,2,2,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node15016x15018 : directEndpoint [4,2,2,2,2,1,1] [2,2,2,2,2,2,1,1] = (-36 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1],-5),([4,2,2,1,1,1,1],16),([4,2,2,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3754x3754,node4008x3754,node2728x3754,by simp⟩

theorem node3720x3754 : directEndpoint [4,4,2,1,1] [2,2,2,2,2,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node16008x15018 : directEndpoint [4,4,2,1,1,1,1] [2,2,2,2,2,2,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1],-5),([4,2,2,1,1,1,1],16),([4,4,2,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4004x3754,node4008x3754,node3720x3754,by simp⟩

theorem node2696x3754 : directEndpoint [4,4,2,2] [2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node10888x15018 : directEndpoint [4,4,2,2,2] [2,2,2,2,2,2,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2],0),([4,2,2,2,2],15),([4,4,2,1,1],-15),([4,4,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2724x3754,node2728x3754,node3720x3754,node2696x3754,by simp⟩

theorem node60040x60074 : directEndpoint [4,4,2,2,2,1,1] [2,2,2,2,2,2,2,1,1] = (-112 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],10),([4,2,2,2,2,1,1],-36),([4,4,2,1,1,1,1],36),([4,4,2,2,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x15018,node15016x15018,node16008x15018,node10888x15018,by simp⟩

theorem node9352x15018 : directEndpoint [4,4,3,3] [2,2,2,2,2,2,1,1] = (20 : ℤ) := by
  decide +kernel

theorem node42120x60074 : directEndpoint [4,4,3,3,2] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],-10),([4,4,2,2,2],30),([4,4,3,3],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x15018,node10888x15018,node9352x15018,by simp⟩

theorem node238728x240298 : directEndpoint [4,4,3,3,2,1,1] [2,2,2,2,2,2,2,2,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,1,1],0),([4,4,2,2,2,1,1],-112),([4,4,3,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59684x60074,node60040x60074,node42120x60074,by simp⟩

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

theorem node59976x60074 : directEndpoint [4,3,3,2,2,1,1] [2,2,2,2,2,2,2,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,1,1],-36),([4,3,3,1,1,1,1],-45),([4,3,3,2,2],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15016x15018,node15944x15018,node10824x15018,by simp⟩

theorem node14472x15018 : directEndpoint [4,4,4,1,1] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem node63624x60074 : directEndpoint [4,4,4,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],-45),([4,4,2,1,1,1,1],36),([4,4,4,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x15018,node16008x15018,node14472x15018,by simp⟩

theorem node10376x15018 : directEndpoint [4,4,4,2] [2,2,2,2,2,2,1,1] = (20 : ℤ) := by
  decide +kernel

theorem node43144x60074 : directEndpoint [4,4,4,2,2] [2,2,2,2,2,2,2,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2],-45),([4,4,2,2,2],30),([4,4,4,1,1],-45),([4,4,4,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10824x15018,node10888x15018,node14472x15018,node10376x15018,by simp⟩

theorem node239752x240298 : directEndpoint [4,4,4,2,2,1,1] [2,2,2,2,2,2,2,2,1,1] = (-504 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,1,1],126),([4,4,2,2,2,1,1],-112),([4,4,4,1,1,1,1],126),([4,4,4,2,2],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59976x60074,node60040x60074,node63624x60074,node43144x60074,by simp⟩

theorem node34952x60074 : directEndpoint [4,4,4,4] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,3,3],20),([4,4,4,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9352x15018,node10376x15018,by simp⟩

theorem node166024x240298 : directEndpoint [4,4,4,4,2] [2,2,2,2,2,2,2,2,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2],0),([4,4,4,2,2],140),([4,4,4,4],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42120x60074,node43144x60074,node34952x60074,by simp⟩

theorem node952456x961194 : directEndpoint [4,4,4,4,2,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-756 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,1,1],112),([4,4,4,2,2,1,1],-504),([4,4,4,4,2],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238728x240298,node239752x240298,node166024x240298,by simp⟩

theorem node16016x15018 : directEndpoint [5,3,2,1,1,1,1] [2,2,2,2,2,2,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem node10896x15018 : directEndpoint [5,3,2,2,2] [2,2,2,2,2,2,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node60048x60074 : directEndpoint [5,3,2,2,2,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],10),([5,3,2,1,1,1,1],-5),([5,3,2,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x15018,node16016x15018,node10896x15018,by simp⟩

theorem node9360x15018 : directEndpoint [5,3,3,3] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem node42128x60074 : directEndpoint [5,3,3,3,2] [2,2,2,2,2,2,2,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],-10),([5,3,2,2,2],15),([5,3,3,3],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x15018,node10896x15018,node9360x15018,by simp⟩

theorem node238736x240298 : directEndpoint [5,3,3,3,2,1,1] [2,2,2,2,2,2,2,2,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,1,1],0),([5,3,2,2,2,1,1],0),([5,3,3,3,2],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59684x60074,node60048x60074,node42128x60074,by simp⟩

theorem node14912x15018 : directEndpoint [7,3,2,1,1] [2,2,2,2,2,2,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem node64064x60074 : directEndpoint [7,3,2,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1],-5),([7,3,2,1,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16016x15018,node14912x15018,by simp⟩

theorem node10816x15018 : directEndpoint [7,3,2,2] [2,2,2,2,2,2,1,1] = (36 : ℤ) := by
  decide +kernel

theorem node43584x60074 : directEndpoint [7,3,2,2,2] [2,2,2,2,2,2,2,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],15),([7,3,2,1,1],-5),([7,3,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x15018,node14912x15018,node10816x15018,by simp⟩

theorem node240192x240298 : directEndpoint [7,3,2,2,2,1,1] [2,2,2,2,2,2,2,2,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,1,1],0),([7,3,2,1,1,1,1],0),([7,3,2,2,2],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60048x60074,node64064x60074,node43584x60074,by simp⟩

theorem node12864x15018 : directEndpoint [7,3,3,1] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem node37440x60074 : directEndpoint [7,3,3,3] [2,2,2,2,2,2,2,1,1] = (-126 : ℤ) := by
  refine certified_endpoint [([5,3,3,3],-45),([7,3,2,2],36),([7,3,3,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9360x15018,node10816x15018,node12864x15018,by simp⟩

theorem node168512x240298 : directEndpoint [7,3,3,3,2] [2,2,2,2,2,2,2,2,1,1] = (-252 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-70),([7,3,2,2,2],56),([7,3,3,3],-126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x60074,node43584x60074,node37440x60074,by simp⟩

theorem node954944x961194 : directEndpoint [7,3,3,3,2,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (378 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1],70),([7,3,2,2,2,1,1],-56),([7,3,3,3,2],-252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238736x240298,node240192x240298,node168512x240298,by simp⟩

theorem node14864x15018 : directEndpoint [5,5,2,1,1] [2,2,2,2,2,2,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node64016x60074 : directEndpoint [5,5,2,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1],36),([5,3,2,1,1,1,1],-5),([5,5,2,1,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16008x15018,node16016x15018,node14864x15018,by simp⟩

theorem node8720x15018 : directEndpoint [5,5,4] [2,2,2,2,2,2,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem node57872x60074 : directEndpoint [5,5,4,1,1] [2,2,2,2,2,2,2,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],-45),([5,5,2,1,1],15),([5,5,4],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x15018,node14864x15018,node8720x15018,by simp⟩

theorem node254480x240298 : directEndpoint [5,5,4,1,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (-252 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1],126),([5,5,2,1,1,1,1],-56),([5,5,4,1,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63624x60074,node64016x60074,node57872x60074,by simp⟩

theorem node10304x15018 : directEndpoint [7,5,2] [2,2,2,2,2,2,1,1] = (10 : ℤ) := by
  decide +kernel

theorem node59456x60074 : directEndpoint [7,5,2,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1],15),([7,3,2,1,1],-5),([7,5,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14864x15018,node14912x15018,node10304x15018,by simp⟩

theorem node256064x240298 : directEndpoint [7,5,2,1,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1],-56),([7,3,2,1,1,1,1],0),([7,5,2,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64016x60074,node64064x60074,node59456x60074,by simp⟩

theorem node34880x60074 : directEndpoint [7,5,4] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node231488x240298 : directEndpoint [7,5,4,1,1] [2,2,2,2,2,2,2,2,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],70),([7,5,2,1,1],0),([7,5,4],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x60074,node59456x60074,node34880x60074,by simp⟩

theorem node1017920x961194 : directEndpoint [7,5,4,1,1,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-378 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1],-252),([7,5,2,1,1,1,1],-56),([7,5,4,1,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node254480x240298,node256064x240298,node231488x240298,by simp⟩

theorem node10768x15018 : directEndpoint [5,5,2,2] [2,2,2,2,2,2,1,1] = (30 : ℤ) := by
  decide +kernel

theorem node12816x15018 : directEndpoint [5,5,3,1] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem node37392x60074 : directEndpoint [5,5,3,3] [2,2,2,2,2,2,2,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([4,4,3,3],20),([5,3,3,3],-45),([5,5,2,2],30),([5,5,3,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9352x15018,node9360x15018,node10768x15018,node12816x15018,by simp⟩

theorem node41488x60074 : directEndpoint [5,5,4,2] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,4,2],20),([5,5,2,2],30),([5,5,4],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10376x15018,node10768x15018,node8720x15018,by simp⟩

theorem node139792x240298 : directEndpoint [5,5,4,4] [2,2,2,2,2,2,2,2,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([4,4,4,4],0),([5,5,3,3],-140),([5,5,4,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node34952x60074,node37392x60074,node41488x60074,by simp⟩

theorem node14400x15018 : directEndpoint [7,5,1,1] [2,2,2,2,2,2,1,1] = (-36 : ℤ) := by
  decide +kernel

theorem node43072x60074 : directEndpoint [7,5,2,2] [2,2,2,2,2,2,2,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([5,5,2,2],30),([7,3,2,2],36),([7,5,1,1],-36),([7,5,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10768x15018,node10816x15018,node14400x15018,node10304x15018,by simp⟩

theorem node51264x60074 : directEndpoint [7,5,3,1] [2,2,2,2,2,2,2,1,1] = (-126 : ℤ) := by
  refine certified_endpoint [([5,5,3,1],-45),([7,3,3,1],-45),([7,5,1,1],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12816x15018,node12864x15018,node14400x15018,by simp⟩

theorem node149568x240298 : directEndpoint [7,5,3,3] [2,2,2,2,2,2,2,2,1,1] = (-504 : ℤ) := by
  refine certified_endpoint [([5,5,3,3],-140),([7,3,3,3],-126),([7,5,2,2],112),([7,5,3,1],-126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node37392x60074,node37440x60074,node43072x60074,node51264x60074,by simp⟩

theorem node165952x240298 : directEndpoint [7,5,4,2] [2,2,2,2,2,2,2,2,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([5,5,4,2],0),([7,5,2,2],112),([7,5,4],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node41488x60074,node43072x60074,node34880x60074,by simp⟩

theorem node559168x961194 : directEndpoint [7,5,4,4] [2,2,2,2,2,2,2,2,2,1,1] = (756 : ℤ) := by
  refine certified_endpoint [([5,5,4,4],140),([7,5,3,3],-504),([7,5,4,2],112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node139792x240298,node149568x240298,node165952x240298,by simp⟩

theorem node15239232x15379112 : directEndpoint [7,5,4,4,2,1,1] [4,2,2,2,2,2,2,2,2,2,1,1] = (2268 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2,1,1],-756),([7,3,3,3,2,1,1],378),([7,5,4,1,1,1,1],-378),([7,5,4,4],756)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node952456x961194,node954944x961194,node1017920x961194,node559168x961194,by simp⟩

theorem pass15379112 : sourceCheck [4,2,2,2,2,2,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node15239232x15379112]
  decide +kernel

theorem node30024x32682 : directEndpoint [4,3,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-36 : ℤ) := by
  decide +kernel

theorem node21064x32682 : directEndpoint [4,3,3,3,2] [2,2,2,2,1,1,1,1,1,1,1] = (-18 : ℤ) := by
  decide +kernel

theorem node119368x130730 : directEndpoint [4,3,3,3,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (54 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,1,1],-36),([4,3,3,3,2],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30024x32682,node21064x32682,by simp⟩

theorem node7508x8170 : directEndpoint [3,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1] = (-72 : ℤ) := by
  decide +kernel

theorem node2004x2042 : directEndpoint [3,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1] = (50 : ℤ) := by
  decide +kernel

theorem node2020x2042 : directEndpoint [3,3,1,1,1,1,1] [2,2,1,1,1,1,1,1,1] = (21 : ℤ) := by
  decide +kernel

theorem node1828x2042 : directEndpoint [3,3,3,1,1] [2,2,1,1,1,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem node7972x8170 : directEndpoint [3,3,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-45 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],50),([3,3,1,1,1,1,1],21),([3,3,3,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x2042,node2020x2042,node1828x2042,by simp⟩

theorem node5412x8170 : directEndpoint [3,3,3,2,2] [2,2,2,1,1,1,1,1,1,1] = (-24 : ℤ) := by
  decide +kernel

theorem node29988x32682 : directEndpoint [3,3,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (141 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,1,1],-72),([3,3,3,1,1,1,1],-45),([3,3,3,2,2],-24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7508x8170,node7972x8170,node5412x8170,by simp⟩

theorem node2024x2042 : directEndpoint [4,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1] = (6 : ℤ) := by
  decide +kernel

theorem node1928x2042 : directEndpoint [4,4,1,1,1] [2,2,1,1,1,1,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node8072x8170 : directEndpoint [4,4,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],21),([4,2,1,1,1,1,1],6),([4,4,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x2042,node2024x2042,node1928x2042,by simp⟩

theorem node7304x8170 : directEndpoint [4,4,3,1,1] [2,2,2,1,1,1,1,1,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem node31880x32682 : directEndpoint [4,4,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],-45),([4,4,1,1,1,1,1],0),([4,4,3,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x8170,node8072x8170,node7304x8170,by simp⟩

theorem node5256x8170 : directEndpoint [4,4,3,2] [2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node21640x32682 : directEndpoint [4,4,3,2,2] [2,2,2,2,1,1,1,1,1,1,1] = (69 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],-24),([4,4,3,1,1],-45),([4,4,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x8170,node7304x8170,node5256x8170,by simp⟩

theorem node119944x130730 : directEndpoint [4,4,3,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-300 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,1,1],141),([4,4,3,1,1,1,1],90),([4,4,3,2,2],69)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29988x32682,node31880x32682,node21640x32682,by simp⟩

theorem node952456x1045844 : directEndpoint [4,4,4,4,2,1,1] [3,2,2,2,2,2,1,1,1,1,1,1,1] = (354 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,1,1],54),([4,4,3,2,2,1,1],-300)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node119368x130730,node119944x130730,by simp⟩

theorem node2032x2042 : directEndpoint [5,1,1,1,1,1,1] [2,2,1,1,1,1,1,1,1] = (-14 : ℤ) := by
  decide +kernel

theorem node1872x2042 : directEndpoint [5,2,2,1,1] [2,2,1,1,1,1,1,1,1] = (-56 : ℤ) := by
  decide +kernel

theorem node8016x8170 : directEndpoint [5,2,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([3,2,2,1,1,1,1],50),([5,1,1,1,1,1,1],-14),([5,2,2,1,1],-56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2004x2042,node2032x2042,node1872x2042,by simp⟩

theorem node5456x8170 : directEndpoint [5,2,2,2,2] [2,2,2,1,1,1,1,1,1,1] = (63 : ℤ) := by
  decide +kernel

theorem node30032x32682 : directEndpoint [5,2,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-255 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,1,1],-72),([5,2,2,1,1,1,1],120),([5,2,2,2,2],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7508x8170,node8016x8170,node5456x8170,by simp⟩

theorem node8128x8170 : directEndpoint [7,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node7488x8170 : directEndpoint [7,2,2,1,1] [2,2,2,1,1,1,1,1,1,1] = (-63 : ℤ) := by
  decide +kernel

theorem node32064x32682 : directEndpoint [7,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (183 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1],120),([7,1,1,1,1,1,1],0),([7,2,2,1,1],-63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8016x8170,node8128x8170,node7488x8170,by simp⟩

theorem node5440x8170 : directEndpoint [7,2,2,2] [2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node21824x32682 : directEndpoint [7,2,2,2,2] [2,2,2,2,1,1,1,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],63),([7,2,2,1,1],-63),([7,2,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8170,node7488x8170,node5440x8170,by simp⟩

theorem node120128x130730 : directEndpoint [7,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-564 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1],-255),([7,2,2,1,1,1,1],183),([7,2,2,2,2],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node30032x32682,node32064x32682,node21824x32682,by simp⟩

theorem node1936x2042 : directEndpoint [5,3,1,1,1] [2,2,1,1,1,1,1,1,1] = (-56 : ℤ) := by
  decide +kernel

theorem node8080x8170 : directEndpoint [5,3,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (63 : ℤ) := by
  refine certified_endpoint [([3,3,1,1,1,1,1],21),([5,1,1,1,1,1,1],-14),([5,3,1,1,1],-56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2020x2042,node2032x2042,node1936x2042,by simp⟩

theorem node7312x8170 : directEndpoint [5,3,3,1,1] [2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node31888x32682 : directEndpoint [5,3,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-102 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],-45),([5,2,2,1,1,1,1],120),([5,3,1,1,1,1,1],63),([5,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x8170,node8016x8170,node8080x8170,node7312x8170,by simp⟩

theorem node7744x8170 : directEndpoint [7,3,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-120 : ℤ) := by
  decide +kernel

theorem node32320x32682 : directEndpoint [7,3,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (183 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1],63),([7,1,1,1,1,1,1],0),([7,3,1,1,1],-120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8080x8170,node8128x8170,node7744x8170,by simp⟩

theorem node4672x8170 : directEndpoint [7,3,3] [2,2,2,1,1,1,1,1,1,1] = (45 : ℤ) := by
  decide +kernel

theorem node29248x32682 : directEndpoint [7,3,3,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-102 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],0),([7,2,2,1,1],-63),([7,3,1,1,1],-120),([7,3,3],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8170,node7488x8170,node7744x8170,node4672x8170,by simp⟩

theorem node127552x130730 : directEndpoint [7,3,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],-102),([7,2,2,1,1,1,1],183),([7,3,1,1,1,1,1],183),([7,3,3,1,1],-102)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x32682,node32064x32682,node32320x32682,node29248x32682,by simp⟩

theorem node954944x1045844 : directEndpoint [7,3,3,3,2,1,1] [3,2,2,2,2,2,1,1,1,1,1,1,1] = (-510 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,1,1],54),([7,2,2,2,2,1,1],-564),([7,3,3,1,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node119368x130730,node120128x130730,node127552x130730,by simp⟩

theorem node7696x8170 : directEndpoint [5,5,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-63 : ℤ) := by
  decide +kernel

theorem node32272x32682 : directEndpoint [5,5,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([4,4,1,1,1,1,1],0),([5,3,1,1,1,1,1],63),([5,5,1,1,1],-63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8072x8170,node8080x8170,node7696x8170,by simp⟩

theorem node6208x8170 : directEndpoint [7,5,1] [2,2,2,1,1,1,1,1,1,1] = (72 : ℤ) := by
  decide +kernel

theorem node30784x32682 : directEndpoint [7,5,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-255 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1],-63),([7,3,1,1,1],-120),([7,5,1],72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7696x8170,node7744x8170,node6208x8170,by simp⟩

theorem node129088x130730 : directEndpoint [7,5,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (564 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1],126),([7,3,1,1,1,1,1],183),([7,5,1,1,1],-255)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32272x32682,node32320x32682,node30784x32682,by simp⟩

theorem node25104x32682 : directEndpoint [5,5,4,1] [2,2,2,2,1,1,1,1,1,1,1] = (-18 : ℤ) := by
  decide +kernel

theorem node26688x32682 : directEndpoint [7,5,2,1] [2,2,2,2,1,1,1,1,1,1,1] = (-36 : ℤ) := by
  decide +kernel

theorem node100416x130730 : directEndpoint [7,5,4,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-54 : ℤ) := by
  refine certified_endpoint [([5,5,4,1],-18),([7,5,2,1],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25104x32682,node26688x32682,by simp⟩

theorem node1017920x1045844 : directEndpoint [7,5,4,1,1,1,1] [3,2,2,2,2,2,1,1,1,1,1,1,1] = (510 : ℤ) := by
  refine certified_endpoint [([7,3,3,1,1,1,1],0),([7,5,1,1,1,1,1],564),([7,5,4,1],-54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127552x130730,node129088x130730,node100416x130730,by simp⟩

theorem node21008x32682 : directEndpoint [5,5,3,2] [2,2,2,2,1,1,1,1,1,1,1] = (69 : ℤ) := by
  decide +kernel

theorem node5264x8170 : directEndpoint [5,3,3,2] [2,2,2,1,1,1,1,1,1,1] = (45 : ℤ) := by
  decide +kernel

theorem node21056x32682 : directEndpoint [7,3,3,2] [2,2,2,2,1,1,1,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([5,3,3,2],45),([7,2,2,2],0),([7,3,3],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5264x8170,node5440x8170,node4672x8170,by simp⟩

theorem node18496x32682 : directEndpoint [7,5,3] [2,2,2,2,1,1,1,1,1,1,1] = (141 : ℤ) := by
  decide +kernel

theorem node84032x130730 : directEndpoint [7,5,3,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (300 : ℤ) := by
  refine certified_endpoint [([5,5,3,2],69),([7,3,3,2],90),([7,5,3],141)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21008x32682,node21056x32682,node18496x32682,by simp⟩

theorem node559168x1045844 : directEndpoint [7,5,4,4] [3,2,2,2,2,2,1,1,1,1,1,1,1] = (-354 : ℤ) := by
  refine certified_endpoint [([7,5,3,2],300),([7,5,4,1],-54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84032x130730,node100416x130730,by simp⟩

theorem node15239232x16733512 : directEndpoint [7,5,4,4,2,1,1] [4,3,2,2,2,2,2,1,1,1,1,1,1,1] = (-1728 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2,1,1],354),([7,3,3,3,2,1,1],-510),([7,5,4,1,1,1,1],510),([7,5,4,4],-354)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node952456x1045844,node954944x1045844,node1017920x1045844,node559168x1045844,by simp⟩

theorem pass16733512 : sourceCheck [4,3,2,2,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node15239232x16733512]
  decide +kernel

#print axioms pass16733512
end
end KiwiLean.S0047.FiniteAtlas24
