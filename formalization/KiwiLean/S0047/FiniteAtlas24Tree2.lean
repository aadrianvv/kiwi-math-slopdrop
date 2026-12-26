import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas24Data
import KiwiLean.S0047.FiniteAtlas24Tree1

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas24
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node3754x4010 : directEndpoint [2,2,2,2,2,1,1] [2,2,2,2,1,1,1,1] = (9 : ℤ) := by
  decide +kernel

theorem node4004x4010 : directEndpoint [3,3,2,1,1,1,1] [2,2,2,2,1,1,1,1] = (13 : ℤ) := by
  decide +kernel

theorem node2724x4010 : directEndpoint [3,3,2,2,2] [2,2,2,2,1,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem node15012x16042 : directEndpoint [3,3,2,2,2,1,1] [2,2,2,2,2,1,1,1,1] = (-30 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1],9),([3,3,2,1,1,1,1],13),([3,3,2,2,2],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3754x4010,node4004x4010,node2724x4010,by simp⟩

theorem node10532x16042 : directEndpoint [3,3,3,3,2] [2,2,2,2,2,1,1,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem node59684x64170 : directEndpoint [3,3,3,3,2,1,1] [2,2,2,2,2,2,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],-30),([3,3,3,3,2],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x16042,node10532x16042,by simp⟩

theorem node4008x4010 : directEndpoint [4,2,2,1,1,1,1] [2,2,2,2,1,1,1,1] = (-24 : ℤ) := by
  decide +kernel

theorem node2728x4010 : directEndpoint [4,2,2,2,2] [2,2,2,2,1,1,1,1] = (-3 : ℤ) := by
  decide +kernel

theorem node15016x16042 : directEndpoint [4,2,2,2,2,1,1] [2,2,2,2,2,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1],9),([4,2,2,1,1,1,1],-24),([4,2,2,2,2],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3754x4010,node4008x4010,node2728x4010,by simp⟩

theorem node3720x4010 : directEndpoint [4,4,2,1,1] [2,2,2,2,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node16008x16042 : directEndpoint [4,4,2,1,1,1,1] [2,2,2,2,2,1,1,1,1] = (-52 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1],13),([4,2,2,1,1,1,1],-24),([4,4,2,1,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4004x4010,node4008x4010,node3720x4010,by simp⟩

theorem node2696x4010 : directEndpoint [4,4,2,2] [2,2,2,2,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem node10888x16042 : directEndpoint [4,4,2,2,2] [2,2,2,2,2,1,1,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2],8),([4,2,2,2,2],-3),([4,4,2,1,1],15),([4,4,2,2],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node2724x4010,node2728x4010,node3720x4010,node2696x4010,by simp⟩

theorem node60040x64170 : directEndpoint [4,4,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1] = (128 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],-30),([4,2,2,2,2,1,1],36),([4,4,2,1,1,1,1],-52),([4,4,2,2,2],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x16042,node15016x16042,node16008x16042,node10888x16042,by simp⟩

theorem node9352x16042 : directEndpoint [4,4,3,3] [2,2,2,2,2,1,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem node42120x64170 : directEndpoint [4,4,3,3,2] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],-10),([4,4,2,2,2],-10),([4,4,3,3],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16042,node10888x16042,node9352x16042,by simp⟩

theorem node238728x256682 : directEndpoint [4,4,3,3,2,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,1,1],40),([4,4,2,2,2,1,1],128),([4,4,3,3,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59684x64170,node60040x64170,node42120x64170,by simp⟩

theorem node4040x4010 : directEndpoint [4,3,1,1,1,1,1] [2,2,2,2,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node3656x4010 : directEndpoint [4,3,3,1,1] [2,2,2,2,1,1,1,1] = (-18 : ℤ) := by
  decide +kernel

theorem node15944x16042 : directEndpoint [4,3,3,1,1,1,1] [2,2,2,2,2,1,1,1,1] = (57 : ℤ) := by
  refine certified_endpoint [([4,2,2,1,1,1,1],-24),([4,3,1,1,1,1,1],15),([4,3,3,1,1],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4008x4010,node4040x4010,node3656x4010,by simp⟩

theorem node10824x16042 : directEndpoint [4,3,3,2,2] [2,2,2,2,2,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node59976x64170 : directEndpoint [4,3,3,2,2,1,1] [2,2,2,2,2,2,1,1,1,1] = (-108 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,1,1],36),([4,3,3,1,1,1,1],57),([4,3,3,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15016x16042,node15944x16042,node10824x16042,by simp⟩

theorem node14472x16042 : directEndpoint [4,4,4,1,1] [2,2,2,2,2,1,1,1,1] = (35 : ℤ) := by
  decide +kernel

theorem node63624x64170 : directEndpoint [4,4,4,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],57),([4,4,2,1,1,1,1],-52),([4,4,4,1,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x16042,node16008x16042,node14472x16042,by simp⟩

theorem node10376x16042 : directEndpoint [4,4,4,2] [2,2,2,2,2,1,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem node43144x64170 : directEndpoint [4,4,4,2,2] [2,2,2,2,2,2,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2],15),([4,4,2,2,2],-10),([4,4,4,1,1],35),([4,4,4,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10824x16042,node10888x16042,node14472x16042,node10376x16042,by simp⟩

theorem node239752x256682 : directEndpoint [4,4,4,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,2,1,1],-108),([4,4,2,2,2,1,1],128),([4,4,4,1,1,1,1],-144),([4,4,4,2,2],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59976x64170,node60040x64170,node63624x64170,node43144x64170,by simp⟩

theorem node34952x64170 : directEndpoint [4,4,4,4] [2,2,2,2,2,2,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([4,4,3,3],-20),([4,4,4,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9352x16042,node10376x16042,by simp⟩

theorem node166024x256682 : directEndpoint [4,4,4,4,2] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2],0),([4,4,4,2,2],-40),([4,4,4,4],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42120x64170,node43144x64170,node34952x64170,by simp⟩

theorem node952456x1026730 : directEndpoint [4,4,4,4,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (588 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,1,1],-168),([4,4,4,2,2,1,1],420),([4,4,4,4,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238728x256682,node239752x256682,node166024x256682,by simp⟩

theorem node16016x16042 : directEndpoint [5,3,2,1,1,1,1] [2,2,2,2,2,1,1,1,1] = (25 : ℤ) := by
  decide +kernel

theorem node10896x16042 : directEndpoint [5,3,2,2,2] [2,2,2,2,2,1,1,1,1] = (35 : ℤ) := by
  decide +kernel

theorem node60048x64170 : directEndpoint [5,3,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,1,1],-30),([5,3,2,1,1,1,1],25),([5,3,2,2,2],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15012x16042,node16016x16042,node10896x16042,by simp⟩

theorem node9360x16042 : directEndpoint [5,3,3,3] [2,2,2,2,2,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem node42128x64170 : directEndpoint [5,3,3,3,2] [2,2,2,2,2,2,1,1,1,1] = (-80 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],-10),([5,3,2,2,2],35),([5,3,3,3],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16042,node10896x16042,node9360x16042,by simp⟩

theorem node238736x256682 : directEndpoint [5,3,3,3,2,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,1,1],40),([5,3,2,2,2,1,1],-90),([5,3,3,3,2],-80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node59684x64170,node60048x64170,node42128x64170,by simp⟩

theorem node14864x16042 : directEndpoint [5,5,2,1,1] [2,2,2,2,2,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem node64016x64170 : directEndpoint [5,5,2,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1],-52),([5,3,2,1,1,1,1],25),([5,5,2,1,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16008x16042,node16016x16042,node14864x16042,by simp⟩

theorem node10768x16042 : directEndpoint [5,5,2,2] [2,2,2,2,2,1,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem node43536x64170 : directEndpoint [5,5,2,2,2] [2,2,2,2,2,2,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2],-10),([5,3,2,2,2],35),([5,5,2,1,1],-35),([5,5,2,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10888x16042,node10896x16042,node14864x16042,node10768x16042,by simp⟩

theorem node240144x256682 : directEndpoint [5,5,2,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-420 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,2,1,1],128),([5,3,2,2,2,1,1],-90),([5,5,2,1,1,1,1],112),([5,5,2,2,2],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60040x64170,node60048x64170,node64016x64170,node43536x64170,by simp⟩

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

theorem node954896x1026730 : directEndpoint [5,5,3,3,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (1008 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,2,1,1],-168),([5,3,3,3,2,1,1],210),([5,5,2,2,2,1,1],-420),([5,5,3,3,2],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238728x256682,node238736x256682,node240144x256682,node168464x256682,by simp⟩

theorem node8720x16042 : directEndpoint [5,5,4] [2,2,2,2,2,1,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem node57872x64170 : directEndpoint [5,5,4,1,1] [2,2,2,2,2,2,1,1,1,1] = (-80 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],35),([5,5,2,1,1],-35),([5,5,4],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x16042,node14864x16042,node8720x16042,by simp⟩

theorem node254480x256682 : directEndpoint [5,5,4,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (336 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1],-144),([5,5,2,1,1,1,1],112),([5,5,4,1,1],-80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63624x64170,node64016x64170,node57872x64170,by simp⟩

theorem node41488x64170 : directEndpoint [5,5,4,2] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,4,2],20),([5,5,2,2],10),([5,5,4],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10376x16042,node10768x16042,node8720x16042,by simp⟩

theorem node172560x256682 : directEndpoint [5,5,4,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,2],-40),([5,5,2,2,2],90),([5,5,4,1,1],-80),([5,5,4,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43144x64170,node43536x64170,node57872x64170,node41488x64170,by simp⟩

theorem node958992x1026730 : directEndpoint [5,5,4,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-1386 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,2,1,1],420),([5,5,2,2,2,1,1],-420),([5,5,4,1,1,1,1],336),([5,5,4,2,2],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node239752x256682,node240144x256682,node254480x256682,node172560x256682,by simp⟩

theorem node139792x256682 : directEndpoint [5,5,4,4] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([4,4,4,4],40),([5,5,3,3],-40),([5,5,4,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node34952x64170,node37392x64170,node41488x64170,by simp⟩

theorem node664080x1026730 : directEndpoint [5,5,4,4,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2],0),([5,5,3,3,2],-210),([5,5,4,2,2],210),([5,5,4,4],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node166024x256682,node168464x256682,node172560x256682,node139792x256682,by simp⟩

theorem node3809808x4106922 : directEndpoint [5,5,4,4,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-3402 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,2,1,1],588),([5,5,3,3,2,1,1],1008),([5,5,4,2,2,1,1],-1386),([5,5,4,4,2],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node952456x1026730,node954896x1026730,node958992x1026730,node664080x1026730,by simp⟩

theorem node14912x16042 : directEndpoint [7,3,2,1,1] [2,2,2,2,2,1,1,1,1] = (-25 : ℤ) := by
  decide +kernel

theorem node64064x64170 : directEndpoint [7,3,2,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (50 : ℤ) := by
  refine certified_endpoint [([5,3,2,1,1,1,1],25),([7,3,2,1,1],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16016x16042,node14912x16042,by simp⟩

theorem node10816x16042 : directEndpoint [7,3,2,2] [2,2,2,2,2,1,1,1,1] = (52 : ℤ) := by
  decide +kernel

theorem node43584x64170 : directEndpoint [7,3,2,2,2] [2,2,2,2,2,2,1,1,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],35),([7,3,2,1,1],-25),([7,3,2,2],52)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x16042,node14912x16042,node10816x16042,by simp⟩

theorem node240192x256682 : directEndpoint [7,3,2,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-252 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2,1,1],-90),([7,3,2,1,1,1,1],50),([7,3,2,2,2],112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node60048x64170,node64064x64170,node43584x64170,by simp⟩

theorem node12864x16042 : directEndpoint [7,3,3,1] [2,2,2,2,2,1,1,1,1] = (-57 : ℤ) := by
  decide +kernel

theorem node37440x64170 : directEndpoint [7,3,3,3] [2,2,2,2,2,2,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([5,3,3,3],-35),([7,3,2,2],52),([7,3,3,1],-57)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9360x16042,node10816x16042,node12864x16042,by simp⟩

theorem node168512x256682 : directEndpoint [7,3,3,3,2] [2,2,2,2,2,2,2,1,1,1,1] = (-336 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-80),([7,3,2,2,2],112),([7,3,3,3],-144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x64170,node43584x64170,node37440x64170,by simp⟩

theorem node954944x1026730 : directEndpoint [7,3,3,3,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (798 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1],210),([7,3,2,2,2,1,1],-252),([7,3,3,3,2],-336)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node238736x256682,node240192x256682,node168512x256682,by simp⟩

theorem node10304x16042 : directEndpoint [7,5,2] [2,2,2,2,2,1,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem node59456x64170 : directEndpoint [7,5,2,1,1] [2,2,2,2,2,2,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1],-35),([7,3,2,1,1],-25),([7,5,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14864x16042,node14912x16042,node10304x16042,by simp⟩

theorem node256064x256682 : directEndpoint [7,5,2,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([5,5,2,1,1,1,1],112),([7,3,2,1,1,1,1],50),([7,5,2,1,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64016x64170,node64064x64170,node59456x64170,by simp⟩

theorem node14400x16042 : directEndpoint [7,5,1,1] [2,2,2,2,2,1,1,1,1] = (-36 : ℤ) := by
  decide +kernel

theorem node43072x64170 : directEndpoint [7,5,2,2] [2,2,2,2,2,2,1,1,1,1] = (128 : ℤ) := by
  refine certified_endpoint [([5,5,2,2],10),([7,3,2,2],52),([7,5,1,1],-36),([7,5,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10768x16042,node10816x16042,node14400x16042,node10304x16042,by simp⟩

theorem node174144x256682 : directEndpoint [7,5,2,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],90),([7,3,2,2,2],112),([7,5,2,1,1],-90),([7,5,2,2],128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x64170,node43584x64170,node59456x64170,node43072x64170,by simp⟩

theorem node960576x1026730 : directEndpoint [7,5,2,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-1344 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,1,1],-420),([7,3,2,2,2,1,1],-252),([7,5,2,1,1,1,1],252),([7,5,2,2,2],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node240144x256682,node240192x256682,node256064x256682,node174144x256682,by simp⟩

theorem node51264x64170 : directEndpoint [7,5,3,1] [2,2,2,2,2,2,1,1,1,1] = (-108 : ℤ) := by
  refine certified_endpoint [([5,5,3,1],-15),([7,3,3,1],-57),([7,5,1,1],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12816x16042,node12864x16042,node14400x16042,by simp⟩

theorem node149568x256682 : directEndpoint [7,5,3,3] [2,2,2,2,2,2,2,1,1,1,1] = (-420 : ℤ) := by
  refine certified_endpoint [([5,5,3,3],-40),([7,3,3,3],-144),([7,5,2,2],128),([7,5,3,1],-108)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node37392x64170,node37440x64170,node43072x64170,node51264x64170,by simp⟩

theorem node673856x1026730 : directEndpoint [7,5,3,3,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (-1386 : ℤ) := by
  refine certified_endpoint [([5,5,3,3,2],-210),([7,3,3,3,2],-336),([7,5,2,2,2],420),([7,5,3,3],-420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node168464x256682,node168512x256682,node174144x256682,node149568x256682,by simp⟩

theorem node3819584x4106922 : directEndpoint [7,5,3,3,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (4536 : ℤ) := by
  refine certified_endpoint [([5,5,3,3,2,1,1],1008),([7,3,3,3,2,1,1],798),([7,5,2,2,2,1,1],-1344),([7,5,3,3,2],-1386)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node954896x1026730,node954944x1026730,node960576x1026730,node673856x1026730,by simp⟩

theorem node34880x64170 : directEndpoint [7,5,4] [2,2,2,2,2,2,1,1,1,1] = (40 : ℤ) := by
  decide +kernel

theorem node231488x256682 : directEndpoint [7,5,4,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],-80),([7,5,2,1,1],-90),([7,5,4],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x64170,node59456x64170,node34880x64170,by simp⟩

theorem node1017920x1026730 : directEndpoint [7,5,4,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (798 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1],336),([7,5,2,1,1,1,1],252),([7,5,4,1,1],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node254480x256682,node256064x256682,node231488x256682,by simp⟩

theorem node165952x256682 : directEndpoint [7,5,4,2] [2,2,2,2,2,2,2,1,1,1,1] = (168 : ℤ) := by
  refine certified_endpoint [([5,5,4,2],0),([7,5,2,2],128),([7,5,4],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node41488x64170,node43072x64170,node34880x64170,by simp⟩

theorem node690240x1026730 : directEndpoint [7,5,4,2,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (1008 : ℤ) := by
  refine certified_endpoint [([5,5,4,2,2],210),([7,5,2,2,2],420),([7,5,4,1,1],-210),([7,5,4,2],168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node172560x256682,node174144x256682,node231488x256682,node165952x256682,by simp⟩

theorem node3835968x4106922 : directEndpoint [7,5,4,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-4536 : ℤ) := by
  refine certified_endpoint [([5,5,4,2,2,1,1],-1386),([7,5,2,2,2,1,1],-1344),([7,5,4,1,1,1,1],798),([7,5,4,2,2],1008)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node958992x1026730,node960576x1026730,node1017920x1026730,node690240x1026730,by simp⟩

theorem node559168x1026730 : directEndpoint [7,5,4,4] [2,2,2,2,2,2,2,2,1,1,1,1] = (588 : ℤ) := by
  refine certified_endpoint [([5,5,4,4],0),([7,5,3,3],-420),([7,5,4,2],168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node139792x256682,node149568x256682,node165952x256682,by simp⟩

theorem node2656320x4106922 : directEndpoint [7,5,4,4,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (3402 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2],420),([7,5,3,3,2],-1386),([7,5,4,2,2],1008),([7,5,4,4],588)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node664080x1026730,node673856x1026730,node690240x1026730,node559168x1026730,by simp⟩

theorem node15239232x16427690 : directEndpoint [7,5,4,4,2,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-15876 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,2,1,1],-3402),([7,5,3,3,2,1,1],4536),([7,5,4,2,2,1,1],-4536),([7,5,4,4,2],3402)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3809808x4106922,node3819584x4106922,node3835968x4106922,node2656320x4106922,by simp⟩

theorem pass16427690 : sourceCheck [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node15239232x16427690]
  decide +kernel

#print axioms pass16427690
end
end KiwiLean.S0047.FiniteAtlas24
