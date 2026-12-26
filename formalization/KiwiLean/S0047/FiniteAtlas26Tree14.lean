import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas26Data
import KiwiLean.S0047.FiniteAtlas26Tree13

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas26
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node54600x65194 : directEndpoint [4,3,2,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem node15688x16298 : directEndpoint [4,3,2,2,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (-30 : ℤ) := by
  decide +kernel

theorem node12872x16298 : directEndpoint [4,3,3,3,1] [2,2,2,2,1,1,1,1,1,1] = (-27 : ℤ) := by
  decide +kernel

theorem node62024x65194 : directEndpoint [4,3,3,3,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1],-30),([4,3,3,1,1,1,1],3),([4,3,3,3,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15688x16298,node15944x16298,node12872x16298,by simp⟩

theorem node217672x260778 : directEndpoint [4,3,3,3,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1],30),([4,3,3,3,1,1,1],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54600x65194,node62024x65194,by simp⟩

theorem node14912x16298 : directEndpoint [7,3,2,1,1] [2,2,2,2,1,1,1,1,1,1] = (-25 : ℤ) := by
  decide +kernel

theorem node10816x16298 : directEndpoint [7,3,2,2] [2,2,2,2,1,1,1,1,1,1] = (76 : ℤ) := by
  decide +kernel

theorem node43584x65194 : directEndpoint [7,3,2,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],19),([7,3,2,1,1],-25),([7,3,2,2],76)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x16298,node14912x16298,node10816x16298,by simp⟩

theorem node37440x65194 : directEndpoint [7,3,3,3] [2,2,2,2,2,1,1,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([5,3,3,3],-17),([7,3,2,2],76),([7,3,3,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9360x16298,node10816x16298,node12864x16298,by simp⟩

theorem node168512x260778 : directEndpoint [7,3,3,3,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-30),([7,3,2,2,2],120),([7,3,3,3],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65194,node43584x65194,node37440x65194,by simp⟩

theorem node1741376x2086228 : directEndpoint [7,3,3,3,2,2,1] [3,2,2,2,2,2,2,1,1,1,1,1,1] = (630 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1],-90),([7,2,2,2,2,2,1],480),([7,3,3,3,2],-240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node217672x260778,node218432x260778,node168512x260778,by simp⟩

theorem node4004x4074 : directEndpoint [3,3,2,1,1,1,1] [2,2,2,1,1,1,1,1,1] = (-25 : ℤ) := by
  decide +kernel

theorem node3720x4074 : directEndpoint [4,4,2,1,1] [2,2,2,1,1,1,1,1,1] = (-27 : ℤ) := by
  decide +kernel

theorem node16008x16298 : directEndpoint [4,4,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (76 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1],-25),([4,2,2,1,1,1,1],24),([4,4,2,1,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4004x4074,node4008x4074,node3720x4074,by simp⟩

theorem node63624x65194 : directEndpoint [4,4,4,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],3),([4,4,2,1,1,1,1],76),([4,4,4,1,1],-17)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x16298,node16008x16298,node14472x16298,by simp⟩

theorem node16016x16298 : directEndpoint [5,3,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (-25 : ℤ) := by
  decide +kernel

theorem node64016x65194 : directEndpoint [5,5,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1],76),([5,3,2,1,1,1,1],-25),([5,5,2,1,1],19)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16008x16298,node16016x16298,node14864x16298,by simp⟩

theorem node254480x260778 : directEndpoint [5,5,4,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1],90),([5,5,2,1,1,1,1],-120),([5,5,4,1,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63624x65194,node64016x65194,node57872x65194,by simp⟩

theorem node12560x16298 : directEndpoint [5,4,4,1] [2,2,2,2,1,1,1,1,1,1] = (-27 : ℤ) := by
  decide +kernel

theorem node13376x16298 : directEndpoint [7,4,2,1] [2,2,2,2,1,1,1,1,1,1] = (-30 : ℤ) := by
  decide +kernel

theorem node50240x65194 : directEndpoint [7,4,4,1] [2,2,2,2,2,1,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([5,4,4,1],-27),([7,3,3,1],3),([7,4,2,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12560x16298,node12864x16298,node13376x16298,by simp⟩

theorem node53312x65194 : directEndpoint [7,6,2,1] [2,2,2,2,2,1,1,1,1,1,1] = (-30 : ℤ) := by
  decide +kernel

theorem node200768x260778 : directEndpoint [7,6,4,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([7,4,4,1],-60),([7,6,2,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node50240x65194,node53312x65194,by simp⟩

theorem node2035776x2086228 : directEndpoint [7,6,4,1,1,1,1] [3,2,2,2,2,2,2,1,1,1,1,1,1] = (630 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1],-240),([7,6,1,1,1,1,1],480),([7,6,4,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node254480x260778,node258112x260778,node200768x260778,by simp⟩

theorem node55644224x66759312 : directEndpoint [7,6,4,4,2,2,1] [5,3,2,2,2,2,2,2,1,1,1,1,1,1] = (1260 : ℤ) := by
  refine certified_endpoint [([7,3,3,3,2,2,1],630),([7,6,4,1,1,1,1],630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1741376x2086228,node2035776x2086228,by simp⟩

theorem pass66759312 : sourceCheck [5,3,2,2,2,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x66759312]
  decide +kernel

theorem node54600x60074 : directEndpoint [4,3,2,2,2,2,1] [2,2,2,2,2,2,2,1,1] = (-14 : ℤ) := by
  decide +kernel

theorem node15688x15018 : directEndpoint [4,3,2,2,1,1,1] [2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem node12872x15018 : directEndpoint [4,3,3,3,1] [2,2,2,2,2,2,1,1] = (25 : ℤ) := by
  decide +kernel

theorem node62024x60074 : directEndpoint [4,3,3,3,1,1,1] [2,2,2,2,2,2,2,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,1,1,1],14),([4,3,3,1,1,1,1],-45),([4,3,3,3,1],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15688x15018,node15944x15018,node12872x15018,by simp⟩

theorem node217672x240298 : directEndpoint [4,3,3,3,2,2,1] [2,2,2,2,2,2,2,2,1,1] = (98 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,2,1],-14),([4,3,3,3,1,1,1],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54600x60074,node62024x60074,by simp⟩

theorem node13632x15018 : directEndpoint [7,2,2,2,1] [2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node62784x60074 : directEndpoint [7,2,2,2,1,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,1,1,1],0),([7,2,1,1,1,1,1],0),([7,2,2,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15696x15018,node16192x15018,node13632x15018,by simp⟩

theorem node218432x240298 : directEndpoint [7,2,2,2,2,2,1] [2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],0),([7,2,2,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x60074,node62784x60074,by simp⟩

theorem node14912x15018 : directEndpoint [7,3,2,1,1] [2,2,2,2,2,2,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem node10816x15018 : directEndpoint [7,3,2,2] [2,2,2,2,2,2,1,1] = (36 : ℤ) := by
  decide +kernel

theorem node43584x60074 : directEndpoint [7,3,2,2,2] [2,2,2,2,2,2,2,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,2],15),([7,3,2,1,1],-5),([7,3,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10896x15018,node14912x15018,node10816x15018,by simp⟩

theorem node37440x60074 : directEndpoint [7,3,3,3] [2,2,2,2,2,2,2,1,1] = (-126 : ℤ) := by
  refine certified_endpoint [([5,3,3,3],-45),([7,3,2,2],36),([7,3,3,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node9360x15018,node10816x15018,node12864x15018,by simp⟩

theorem node168512x240298 : directEndpoint [7,3,3,3,2] [2,2,2,2,2,2,2,2,1,1] = (-252 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-70),([7,3,2,2,2],56),([7,3,3,3],-126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x60074,node43584x60074,node37440x60074,by simp⟩

theorem node1741376x1922388 : directEndpoint [7,3,3,3,2,2,1] [3,2,2,2,2,2,2,2,2,1,1] = (350 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1],98),([7,2,2,2,2,2,1],0),([7,3,3,3,2],-252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node217672x240298,node218432x240298,node168512x240298,by simp⟩

theorem node4004x3754 : directEndpoint [3,3,2,1,1,1,1] [2,2,2,2,2,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem node3720x3754 : directEndpoint [4,4,2,1,1] [2,2,2,2,2,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node16008x15018 : directEndpoint [4,4,2,1,1,1,1] [2,2,2,2,2,2,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([3,3,2,1,1,1,1],-5),([4,2,2,1,1,1,1],16),([4,4,2,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4004x3754,node4008x3754,node3720x3754,by simp⟩

theorem node63624x60074 : directEndpoint [4,4,4,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([4,3,3,1,1,1,1],-45),([4,4,2,1,1,1,1],36),([4,4,4,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15944x15018,node16008x15018,node14472x15018,by simp⟩

theorem node16016x15018 : directEndpoint [5,3,2,1,1,1,1] [2,2,2,2,2,2,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem node64016x60074 : directEndpoint [5,5,2,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([4,4,2,1,1,1,1],36),([5,3,2,1,1,1,1],-5),([5,5,2,1,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16008x15018,node16016x15018,node14864x15018,by simp⟩

theorem node254480x240298 : directEndpoint [5,5,4,1,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (-252 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1,1,1],126),([5,5,2,1,1,1,1],-56),([5,5,4,1,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63624x60074,node64016x60074,node57872x60074,by simp⟩

theorem node15424x15018 : directEndpoint [7,4,1,1,1] [2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node64576x60074 : directEndpoint [7,4,1,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,4,1,1,1,1,1],0),([7,2,1,1,1,1,1],0),([7,4,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16144x15018,node16192x15018,node15424x15018,by simp⟩

theorem node258112x240298 : directEndpoint [7,6,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([7,4,1,1,1,1,1],0),([7,6,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64576x60074,node61504x60074,by simp⟩

theorem node12560x15018 : directEndpoint [5,4,4,1] [2,2,2,2,2,2,1,1] = (25 : ℤ) := by
  decide +kernel

theorem node13376x15018 : directEndpoint [7,4,2,1] [2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem node50240x60074 : directEndpoint [7,4,4,1] [2,2,2,2,2,2,2,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([5,4,4,1],25),([7,3,3,1],-45),([7,4,2,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node12560x15018,node12864x15018,node13376x15018,by simp⟩

theorem node53312x60074 : directEndpoint [7,6,2,1] [2,2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem node200768x240298 : directEndpoint [7,6,4,1] [2,2,2,2,2,2,2,2,1,1] = (98 : ℤ) := by
  refine certified_endpoint [([7,4,4,1],84),([7,6,2,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node50240x60074,node53312x60074,by simp⟩

theorem node2035776x1922388 : directEndpoint [7,6,4,1,1,1,1] [3,2,2,2,2,2,2,2,2,1,1] = (350 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1],-252),([7,6,1,1,1,1,1],0),([7,6,4,1],98)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node254480x240298,node258112x240298,node200768x240298,by simp⟩

theorem node55644224x61516432 : directEndpoint [7,6,4,4,2,2,1] [5,3,2,2,2,2,2,2,2,2,1,1] = (700 : ℤ) := by
  refine certified_endpoint [([7,3,3,3,2,2,1],350),([7,6,4,1,1,1,1],350)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1741376x1922388,node2035776x1922388,by simp⟩

theorem pass61516432 : sourceCheck [5,3,2,2,2,2,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x61516432]
  decide +kernel

theorem node21064x32682 : directEndpoint [4,3,3,3,2] [2,2,2,2,1,1,1,1,1,1,1] = (-18 : ℤ) := by
  decide +kernel

theorem node217672x261460 : directEndpoint [4,3,3,3,2,2,1] [3,2,2,2,2,1,1,1,1,1,1,1] = (-27 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1],-45),([4,3,3,3,2],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27304x32682,node21064x32682,by simp⟩

theorem node8128x8170 : directEndpoint [7,1,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node32064x32682 : directEndpoint [7,2,2,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (183 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1],120),([7,1,1,1,1,1,1],0),([7,2,2,1,1],-63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8016x8170,node8128x8170,node7488x8170,by simp⟩

theorem node218432x261460 : directEndpoint [7,2,2,2,2,2,1] [3,2,2,2,2,1,1,1,1,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1],-45),([7,2,2,1,1,1,1],183),([7,2,2,2,2],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27304x32682,node32064x32682,node21824x32682,by simp⟩

theorem node168512x261460 : directEndpoint [7,3,3,3,2] [3,2,2,2,2,1,1,1,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],-18),([7,2,2,2,2],126),([7,3,3,1,1],-102)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x32682,node21824x32682,node29248x32682,by simp⟩

theorem node1741376x2091684 : directEndpoint [7,3,3,3,2,2,1] [3,3,2,2,2,2,1,1,1,1,1,1,1] = (-225 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1],-27),([7,2,2,2,2,2,1],12),([7,3,3,3,2],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node217672x261460,node218432x261460,node168512x261460,by simp⟩

theorem node25104x32682 : directEndpoint [5,5,4,1] [2,2,2,2,1,1,1,1,1,1,1] = (-18 : ℤ) := by
  decide +kernel

theorem node254480x261460 : directEndpoint [5,5,4,1,1,1,1] [3,2,2,2,2,1,1,1,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],-102),([5,5,1,1,1,1,1],126),([5,5,4,1],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x32682,node32272x32682,node25104x32682,by simp⟩

theorem node32320x32682 : directEndpoint [7,3,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (183 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1],63),([7,1,1,1,1,1,1],0),([7,3,1,1,1],-120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8080x8170,node8128x8170,node7744x8170,by simp⟩

theorem node258112x261460 : directEndpoint [7,6,1,1,1,1,1] [3,2,2,2,2,1,1,1,1,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1],126),([7,3,1,1,1,1,1],183),([7,6,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32272x32682,node32320x32682,node28736x32682,by simp⟩

theorem node200768x261460 : directEndpoint [7,6,4,1] [3,2,2,2,2,1,1,1,1,1,1,1] = (-27 : ℤ) := by
  refine certified_endpoint [([5,5,4,1],-18),([7,6,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25104x32682,node28736x32682,by simp⟩

theorem node2035776x2091684 : directEndpoint [7,6,4,1,1,1,1] [3,3,2,2,2,2,1,1,1,1,1,1,1] = (-225 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1],210),([7,6,1,1,1,1,1],12),([7,6,4,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node254480x261460,node258112x261460,node200768x261460,by simp⟩

theorem node55644224x66933904 : directEndpoint [7,6,4,4,2,2,1] [5,3,3,2,2,2,2,1,1,1,1,1,1,1] = (-450 : ℤ) := by
  refine certified_endpoint [([7,3,3,3,2,2,1],-225),([7,6,4,1,1,1,1],-225)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1741376x2091684,node2035776x2091684,by simp⟩

theorem pass66933904 : sourceCheck [5,3,3,2,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x66933904]
  decide +kernel

theorem node21064x31402 : directEndpoint [4,3,3,3,2] [2,2,2,2,2,2,1,1,1] = (-30 : ℤ) := by
  decide +kernel

theorem node217672x251220 : directEndpoint [4,3,3,3,2,2,1] [3,2,2,2,2,2,2,1,1,1] = (9 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1],-21),([4,3,3,3,2],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27304x31402,node21064x31402,by simp⟩

theorem node8128x7850 : directEndpoint [7,1,1,1,1,1,1] [2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node32064x31402 : directEndpoint [7,2,2,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1],0),([7,1,1,1,1,1,1],0),([7,2,2,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8016x7850,node8128x7850,node7488x7850,by simp⟩

theorem node218432x251220 : directEndpoint [7,2,2,2,2,2,1] [3,2,2,2,2,2,2,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,2,1],-21),([7,2,2,1,1,1,1],15),([7,2,2,2,2],54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27304x31402,node32064x31402,node21824x31402,by simp⟩

theorem node168512x251220 : directEndpoint [7,3,3,3,2] [3,2,2,2,2,2,2,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2],-30),([7,2,2,2,2],54),([7,3,3,1,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21064x31402,node21824x31402,node29248x31402,by simp⟩

theorem node1741376x2009764 : directEndpoint [7,3,3,3,2,2,1] [3,3,2,2,2,2,2,2,1,1,1] = (-45 : ℤ) := by
  refine certified_endpoint [([4,3,3,3,2,2,1],9),([7,2,2,2,2,2,1],-60),([7,3,3,3,2],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node217672x251220,node218432x251220,node168512x251220,by simp⟩

theorem node25104x31402 : directEndpoint [5,5,4,1] [2,2,2,2,2,2,1,1,1] = (-30 : ℤ) := by
  decide +kernel

theorem node254480x251220 : directEndpoint [5,5,4,1,1,1,1] [3,2,2,2,2,2,2,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],30),([5,5,1,1,1,1,1],54),([5,5,4,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x31402,node32272x31402,node25104x31402,by simp⟩

theorem node32320x31402 : directEndpoint [7,3,1,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1],15),([7,1,1,1,1,1,1],0),([7,3,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8080x7850,node8128x7850,node7744x7850,by simp⟩

theorem node258112x251220 : directEndpoint [7,6,1,1,1,1,1] [3,2,2,2,2,2,2,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1],54),([7,3,1,1,1,1,1],15),([7,6,1,1],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node32272x31402,node32320x31402,node28736x31402,by simp⟩

theorem node200768x251220 : directEndpoint [7,6,4,1] [3,2,2,2,2,2,2,1,1,1] = (9 : ℤ) := by
  refine certified_endpoint [([5,5,4,1],-30),([7,6,1,1],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25104x31402,node28736x31402,by simp⟩

theorem node2035776x2009764 : directEndpoint [7,6,4,1,1,1,1] [3,3,2,2,2,2,2,2,1,1,1] = (-45 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1],-6),([7,6,1,1,1,1,1],-60),([7,6,4,1],9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node254480x251220,node258112x251220,node200768x251220,by simp⟩

theorem node55644224x64312464 : directEndpoint [7,6,4,4,2,2,1] [5,3,3,2,2,2,2,2,2,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([7,3,3,3,2,2,1],-45),([7,6,4,1,1,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1741376x2009764,node2035776x2009764,by simp⟩

theorem pass64312464 : sourceCheck [5,3,3,2,2,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x64312464]
  decide +kernel

theorem node8128x8190 : directEndpoint [7,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node7488x8190 : directEndpoint [7,2,2,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (945 : ℤ) := by
  decide +kernel

theorem node32064x32762 : directEndpoint [7,2,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-2145 : ℤ) := by
  refine certified_endpoint [([5,2,2,1,1,1,1],-1200),([7,1,1,1,1,1,1],0),([7,2,2,1,1],945)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8016x8190,node8128x8190,node7488x8190,by simp⟩

theorem node7744x8190 : directEndpoint [7,3,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1] = (1200 : ℤ) := by
  decide +kernel

theorem node32320x32762 : directEndpoint [7,3,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-2145 : ℤ) := by
  refine certified_endpoint [([5,3,1,1,1,1,1],-945),([7,1,1,1,1,1,1],0),([7,3,1,1,1],1200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8080x8190,node8128x8190,node7744x8190,by simp⟩

theorem node127552x131050 : directEndpoint [7,3,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],-570),([7,2,2,1,1,1,1],-2145),([7,3,1,1,1,1,1],-2145),([7,3,3,1,1],-570)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x32762,node32064x32762,node32320x32762,node29248x32762,by simp⟩

theorem node27200x32762 : directEndpoint [7,3,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1750 : ℤ) := by
  decide +kernel

theorem node102976x131050 : directEndpoint [7,3,3,3,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (1400 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],220),([7,3,2,2,1],-1750),([7,3,3,1,1],-570)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32762,node27200x32762,node29248x32762,by simp⟩

theorem node1741376x2096808 : directEndpoint [7,3,3,3,2,2,1] [4,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1350 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1],-2750),([7,3,3,1,1,1,1],0),([7,3,3,3,1],1400)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108836x131050,node127552x131050,node102976x131050,by simp⟩

theorem node32016x32762 : directEndpoint [5,4,2,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1750 : ℤ) := by
  decide +kernel

theorem node127248x131050 : directEndpoint [5,4,4,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1400 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],-570),([5,4,2,1,1,1,1],-1750),([5,4,4,1,1],220)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x32762,node32016x32762,node28944x32762,by simp⟩

theorem node2035776x2096808 : directEndpoint [7,6,4,1,1,1,1] [4,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-1350 : ℤ) := by
  refine certified_endpoint [([5,4,4,1,1,1,1],-1400),([7,3,3,1,1,1,1],0),([7,6,4],2750)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node127248x131050,node127552x131050,node69696x131050,by simp⟩

theorem node55644224x67097872 : directEndpoint [7,6,4,4,2,2,1] [5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = (-2700 : ℤ) := by
  refine certified_endpoint [([7,3,3,3,2,2,1],-1350),([7,6,4,1,1,1,1],-1350)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1741376x2096808,node2035776x2096808,by simp⟩

theorem pass67097872 : sourceCheck [5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67097872]
  decide +kernel

#print axioms pass67097872
end
end KiwiLean.S0047.FiniteAtlas26
