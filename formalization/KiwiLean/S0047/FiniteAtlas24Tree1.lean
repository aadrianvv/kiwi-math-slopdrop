import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas24Data
import KiwiLean.S0047.FiniteAtlas24Tree0

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas24
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node3754x4090 : directEndpoint [2,2,2,2,2,1,1] [2,2,1,1,1,1,1,1,1,1] = (49 : ℤ) := by
  decide +kernel

theorem node4004x4090 : directEndpoint [3,3,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1] = (105 : ℤ) := by
  decide +kernel

theorem node2724x4090 : directEndpoint [3,3,2,2,2] [2,2,1,1,1,1,1,1,1,1] = (56 : ℤ) := by
  decide +kernel

theorem node15012x16362 : directEndpoint [3,3,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1],49),([3,3,2,1,1,1,1],105),([3,3,2,2,2],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3754x4090,node4004x4090,node2724x4090,by simp⟩

theorem node10532x16362 : directEndpoint [3,3,3,3,2] [2,2,2,1,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  decide +kernel

theorem node59684x65450 : directEndpoint [3,3,3,3,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],-210),([3,3,3,3,2],-42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x16362,node10532x16362,by simp⟩

theorem node4008x4090 : directEndpoint [4,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1] = (56 : ℤ) := by
  decide +kernel

theorem node2728x4090 : directEndpoint [4,2,2,2,2] [2,2,1,1,1,1,1,1,1,1] = (29 : ℤ) := by
  decide +kernel

theorem node15016x16362 : directEndpoint [4,2,2,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-36 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1],49),([4,2,2,1,1,1,1],56),([4,2,2,2,2],29)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3754x4090,node4008x4090,node2728x4090,by simp⟩

theorem node3720x4090 : directEndpoint [4,4,2,1,1] [2,2,1,1,1,1,1,1,1,1] = (-21 : ℤ) := by
  decide +kernel

theorem node16008x16362 : directEndpoint [4,4,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1],105),([4,2,2,1,1,1,1],56),([4,4,2,1,1],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4004x4090,node4008x4090,node3720x4090,by simp⟩

theorem node2696x4090 : directEndpoint [4,4,2,2] [2,2,1,1,1,1,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem node10888x16362 : directEndpoint [4,4,2,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2],56),([4,2,2,2,2],29),([4,4,2,1,1],-21),([4,4,2,2],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2724x4090,node2728x4090,node3720x4090,node2696x4090,by simp⟩

theorem node60040x65450 : directEndpoint [4,4,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (192 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],-210),([4,2,2,2,2,1,1],-36),([4,4,2,1,1,1,1],-28),([4,4,2,2,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x16362,node15016x16362,node16008x16362,node10888x16362,by simp⟩

theorem node9352x16362 : directEndpoint [4,4,3,3] [2,2,2,1,1,1,1,1,1,1,1] = (4 : ℤ) := by
  decide +kernel

theorem node42120x65450 : directEndpoint [4,4,3,3,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],-42),([4,4,2,2,2],10),([4,4,3,3],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16362,node10888x16362,node9352x16362,by simp⟩

theorem node238728x261802 : directEndpoint [4,4,3,3,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-480 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,1,1],252),([4,4,2,2,2,1,1],192),([4,4,3,3,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59684x65450,node60040x65450,node42120x65450,by simp⟩

theorem node4040x4090 : directEndpoint [4,3,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1] = (7 : ℤ) := by
  decide +kernel

theorem node3656x4090 : directEndpoint [4,3,3,1,1] [2,2,1,1,1,1,1,1,1,1] = (14 : ℤ) := by
  decide +kernel

theorem node15944x16362 : directEndpoint [4,3,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-63 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1],56),([4,3,1,1,1,1,1],7),([4,3,3,1,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4008x4090,node4040x4090,node3656x4090,by simp⟩

theorem node10824x16362 : directEndpoint [4,3,3,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (-9 : ℤ) := by
  decide +kernel

theorem node59976x65450 : directEndpoint [4,3,3,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (108 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,1,1],-36),([4,3,3,1,1,1,1],-63),([4,3,3,2,2],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15016x16362,node15944x16362,node10824x16362,by simp⟩

theorem node14472x16362 : directEndpoint [4,4,4,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-49 : ℤ) := by
  decide +kernel

theorem node63624x65450 : directEndpoint [4,4,4,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],-63),([4,4,2,1,1,1,1],-28),([4,4,4,1,1],-49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x16362,node16008x16362,node14472x16362,by simp⟩

theorem node10376x16362 : directEndpoint [4,4,4,2] [2,2,2,1,1,1,1,1,1,1,1] = (-4 : ℤ) := by
  decide +kernel

theorem node43144x65450 : directEndpoint [4,4,4,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (64 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2],-9),([4,4,2,2,2],10),([4,4,4,1,1],-49),([4,4,4,2],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10824x16362,node10888x16362,node14472x16362,node10376x16362,by simp⟩

theorem node239752x261802 : directEndpoint [4,4,4,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-64 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,1,1],108),([4,4,2,2,2,1,1],192),([4,4,4,1,1,1,1],84),([4,4,4,2,2],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59976x65450,node60040x65450,node63624x65450,node43144x65450,by simp⟩

theorem node34952x65450 : directEndpoint [4,4,4,4] [2,2,2,2,1,1,1,1,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([4,4,3,3],4),([4,4,4,2],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9352x16362,node10376x16362,by simp⟩

theorem node166024x261802 : directEndpoint [4,4,4,4,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2],36),([4,4,4,2,2],64),([4,4,4,4],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42120x65450,node43144x65450,node34952x65450,by simp⟩

theorem node952456x1047210 : directEndpoint [4,4,4,4,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (396 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,1,1],-480),([4,4,4,2,2,1,1],-64),([4,4,4,4,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238728x261802,node239752x261802,node166024x261802,by simp⟩

theorem node16016x16362 : directEndpoint [5,3,2,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (245 : ℤ) := by
  decide +kernel

theorem node10896x16362 : directEndpoint [5,3,2,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (175 : ℤ) := by
  decide +kernel

theorem node60048x65450 : directEndpoint [5,3,2,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-630 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],-210),([5,3,2,1,1,1,1],245),([5,3,2,2,2],175)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x16362,node16016x16362,node10896x16362,by simp⟩

theorem node9360x16362 : directEndpoint [5,3,3,3] [2,2,2,1,1,1,1,1,1,1,1] = (49 : ℤ) := by
  decide +kernel

theorem node42128x65450 : directEndpoint [5,3,3,3,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],-42),([5,3,2,2,2],175),([5,3,3,3],49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16362,node10896x16362,node9360x16362,by simp⟩

theorem node238736x261802 : directEndpoint [5,3,3,3,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (1050 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,1,1],252),([5,3,2,2,2,1,1],-630),([5,3,3,3,2],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59684x65450,node60048x65450,node42128x65450,by simp⟩

theorem node14864x16362 : directEndpoint [5,5,2,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-175 : ℤ) := by
  decide +kernel

theorem node64016x65450 : directEndpoint [5,5,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (448 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1],-28),([5,3,2,1,1,1,1],245),([5,5,2,1,1],-175)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16008x16362,node16016x16362,node14864x16362,by simp⟩

theorem node10768x16362 : directEndpoint [5,5,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem node43536x65450 : directEndpoint [5,5,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (330 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],10),([5,3,2,2,2],175),([5,5,2,1,1],-175),([5,5,2,2],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x16362,node10896x16362,node14864x16362,node10768x16362,by simp⟩

theorem node240144x261802 : directEndpoint [5,5,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1600 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,1,1],192),([5,3,2,2,2,1,1],-630),([5,5,2,1,1,1,1],448),([5,5,2,2,2],330)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60040x65450,node60048x65450,node64016x65450,node43536x65450,by simp⟩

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

theorem node954896x1047210 : directEndpoint [5,5,3,3,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (3600 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,1,1],-480),([5,3,3,3,2,1,1],1050),([5,5,2,2,2,1,1],-1600),([5,5,3,3,2],-470)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238728x261802,node238736x261802,node240144x261802,node168464x261802,by simp⟩

theorem node8720x16362 : directEndpoint [5,5,4] [2,2,2,1,1,1,1,1,1,1,1] = (42 : ℤ) := by
  decide +kernel

theorem node57872x65450 : directEndpoint [5,5,4,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],-49),([5,5,2,1,1],-175),([5,5,4],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x16362,node14864x16362,node8720x16362,by simp⟩

theorem node254480x261802 : directEndpoint [5,5,4,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (532 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1],84),([5,5,2,1,1,1,1],448),([5,5,4,1,1],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63624x65450,node64016x65450,node57872x65450,by simp⟩

theorem node41488x65450 : directEndpoint [5,5,4,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([4,4,4,2],-4),([5,5,2,2],-10),([5,5,4],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10376x16362,node10768x16362,node8720x16362,by simp⟩

theorem node172560x261802 : directEndpoint [5,5,4,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (470 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,2],64),([5,5,2,2,2],330),([5,5,4,1,1],-168),([5,5,4,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43144x65450,node43536x65450,node57872x65450,node41488x65450,by simp⟩

theorem node958992x1047210 : directEndpoint [5,5,4,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-2538 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,2,1,1],-64),([5,5,2,2,2,1,1],-1600),([5,5,4,1,1,1,1],532),([5,5,4,2,2],470)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239752x261802,node240144x261802,node254480x261802,node172560x261802,by simp⟩

theorem node139792x261802 : directEndpoint [5,5,4,4] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([4,4,4,4],-8),([5,5,3,3],64),([5,5,4,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node34952x65450,node37392x65450,node41488x65450,by simp⟩

theorem node664080x1047210 : directEndpoint [5,5,4,4,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (900 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2],20),([5,5,3,3,2],-470),([5,5,4,2,2],470),([5,5,4,4],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node166024x261802,node168464x261802,node172560x261802,node139792x261802,by simp⟩

theorem node3809808x4188842 : directEndpoint [5,5,4,4,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-7434 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2,1,1],396),([5,5,3,3,2,1,1],3600),([5,5,4,2,2,1,1],-2538),([5,5,4,4,2],900)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node952456x1047210,node954896x1047210,node958992x1047210,node664080x1047210,by simp⟩

theorem node14912x16362 : directEndpoint [7,3,2,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-245 : ℤ) := by
  decide +kernel

theorem node64064x65450 : directEndpoint [7,3,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (490 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1],245),([7,3,2,1,1],-245)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16016x16362,node14912x16362,by simp⟩

theorem node10816x16362 : directEndpoint [7,3,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (28 : ℤ) := by
  decide +kernel

theorem node43584x65450 : directEndpoint [7,3,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (448 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],175),([7,3,2,1,1],-245),([7,3,2,2],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x16362,node14912x16362,node10816x16362,by simp⟩

theorem node240192x261802 : directEndpoint [7,3,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1568 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,1,1],-630),([7,3,2,1,1,1,1],490),([7,3,2,2,2],448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60048x65450,node64064x65450,node43584x65450,by simp⟩

theorem node12864x16362 : directEndpoint [7,3,3,1] [2,2,2,1,1,1,1,1,1,1,1] = (63 : ℤ) := by
  decide +kernel

theorem node37440x65450 : directEndpoint [7,3,3,3] [2,2,2,2,1,1,1,1,1,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([5,3,3,3],49),([7,3,2,2],28),([7,3,3,1],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9360x16362,node10816x16362,node12864x16362,by simp⟩

theorem node168512x261802 : directEndpoint [7,3,3,3,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-532 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-168),([7,3,2,2,2],448),([7,3,3,3],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65450,node43584x65450,node37440x65450,by simp⟩

theorem node954944x1047210 : directEndpoint [7,3,3,3,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (3150 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1],1050),([7,3,2,2,2,1,1],-1568),([7,3,3,3,2],-532)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238736x261802,node240192x261802,node168512x261802,by simp⟩

theorem node10304x16362 : directEndpoint [7,5,2] [2,2,2,1,1,1,1,1,1,1,1] = (210 : ℤ) := by
  decide +kernel

theorem node59456x65450 : directEndpoint [7,5,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-630 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1],-175),([7,3,2,1,1],-245),([7,5,2],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14864x16362,node14912x16362,node10304x16362,by simp⟩

theorem node256064x261802 : directEndpoint [7,5,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (1568 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1],448),([7,3,2,1,1,1,1],490),([7,5,2,1,1],-630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64016x65450,node64064x65450,node59456x65450,by simp⟩

theorem node14400x16362 : directEndpoint [7,5,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (36 : ℤ) := by
  decide +kernel

theorem node43072x65450 : directEndpoint [7,5,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (192 : ℤ) := by
  refine certified_endpoint [([5,5,2,2],-10),([7,3,2,2],28),([7,5,1,1],36),([7,5,2],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10768x16362,node10816x16362,node14400x16362,node10304x16362,by simp⟩

theorem node174144x261802 : directEndpoint [7,5,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (1600 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],330),([7,3,2,2,2],448),([7,5,2,1,1],-630),([7,5,2,2],192)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x65450,node43584x65450,node59456x65450,node43072x65450,by simp⟩

theorem node960576x1047210 : directEndpoint [7,5,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-6336 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,1,1],-1600),([7,3,2,2,2,1,1],-1568),([7,5,2,1,1,1,1],1568),([7,5,2,2,2],1600)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240144x261802,node240192x261802,node256064x261802,node174144x261802,by simp⟩

theorem node51264x65450 : directEndpoint [7,5,3,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (108 : ℤ) := by
  refine certified_endpoint [([5,5,3,1],9),([7,3,3,1],63),([7,5,1,1],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12816x16362,node12864x16362,node14400x16362,by simp⟩

theorem node149568x261802 : directEndpoint [7,5,3,3] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (64 : ℤ) := by
  refine certified_endpoint [([5,5,3,3],64),([7,3,3,3],84),([7,5,2,2],192),([7,5,3,1],108)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node37392x65450,node37440x65450,node43072x65450,node51264x65450,by simp⟩

theorem node673856x1047210 : directEndpoint [7,5,3,3,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-2538 : ℤ) := by
  refine certified_endpoint [([5,5,3,3,2],-470),([7,3,3,3,2],-532),([7,5,2,2,2],1600),([7,5,3,3],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node168464x261802,node168512x261802,node174144x261802,node149568x261802,by simp⟩

theorem node3819584x4188842 : directEndpoint [7,5,3,3,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (15624 : ℤ) := by
  refine certified_endpoint [([5,5,3,3,2,1,1],3600),([7,3,3,3,2,1,1],3150),([7,5,2,2,2,1,1],-6336),([7,5,3,3,2],-2538)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node954896x1047210,node954944x1047210,node960576x1047210,node673856x1047210,by simp⟩

theorem node34880x65450 : directEndpoint [7,5,4] [2,2,2,2,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  decide +kernel

theorem node231488x261802 : directEndpoint [7,5,4,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1050 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],-168),([7,5,2,1,1],-630),([7,5,4],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65450,node59456x65450,node34880x65450,by simp⟩

theorem node1017920x1047210 : directEndpoint [7,5,4,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (3150 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1],532),([7,5,2,1,1,1,1],1568),([7,5,4,1,1],-1050)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node254480x261802,node256064x261802,node231488x261802,by simp⟩

theorem node165952x261802 : directEndpoint [7,5,4,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (480 : ℤ) := by
  refine certified_endpoint [([5,5,4,2],36),([7,5,2,2],192),([7,5,4],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node41488x65450,node43072x65450,node34880x65450,by simp⟩

theorem node690240x1047210 : directEndpoint [7,5,4,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (3600 : ℤ) := by
  refine certified_endpoint [([5,5,4,2,2],470),([7,5,2,2,2],1600),([7,5,4,1,1],-1050),([7,5,4,2],480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node172560x261802,node174144x261802,node231488x261802,node165952x261802,by simp⟩

theorem node3835968x4188842 : directEndpoint [7,5,4,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-15624 : ℤ) := by
  refine certified_endpoint [([5,5,4,2,2,1,1],-2538),([7,5,2,2,2,1,1],-6336),([7,5,4,1,1,1,1],3150),([7,5,4,2,2],3600)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node958992x1047210,node960576x1047210,node1017920x1047210,node690240x1047210,by simp⟩

theorem node559168x1047210 : directEndpoint [7,5,4,4] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (396 : ℤ) := by
  refine certified_endpoint [([5,5,4,4],-20),([7,5,3,3],64),([7,5,4,2],480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node139792x261802,node149568x261802,node165952x261802,by simp⟩

theorem node2656320x4188842 : directEndpoint [7,5,4,4,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (7434 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2],900),([7,5,3,3,2],-2538),([7,5,4,2,2],3600),([7,5,4,4],396)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node664080x1047210,node673856x1047210,node690240x1047210,node559168x1047210,by simp⟩

theorem node15239232x16755370 : directEndpoint [7,5,4,4,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-46116 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,1,1],-7434),([7,5,3,3,2,1,1],15624),([7,5,4,2,2,1,1],-15624),([7,5,4,4,2],7434)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3809808x4188842,node3819584x4188842,node3835968x4188842,node2656320x4188842,by simp⟩

theorem pass16755370 : sourceCheck [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node15239232x16755370]
  decide +kernel

#print axioms pass16755370
end
end KiwiLean.S0047.FiniteAtlas24
