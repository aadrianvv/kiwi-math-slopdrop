import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas25Data
import KiwiLean.S0047.FiniteAtlas25Tree3

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas25
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node7850x8148 : directEndpoint [2,2,2,2,2,1,1,1] [3,2,2,1,1,1,1,1,1] = (17 : ℤ) := by
  decide +kernel

theorem node8144x8148 : directEndpoint [5,2,1,1,1,1,1,1] [3,2,2,1,1,1,1,1,1] = (-21 : ℤ) := by
  decide +kernel

theorem node5456x8148 : directEndpoint [5,2,2,2,2] [3,2,2,1,1,1,1,1,1] = (-11 : ℤ) := by
  decide +kernel

theorem node62800x65188 : directEndpoint [5,2,2,2,2,1,1,1] [3,3,2,2,1,1,1,1,1,1] = (-15 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1,1],17),([5,2,1,1,1,1,1,1],-21),([5,2,2,2,2],-11)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7850x8148,node8144x8148,node5456x8148,by simp⟩

theorem node64656x65188 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,2,2,1,1,1,1,1,1] = (53 : ℤ) := by
  decide +kernel

theorem node42128x65188 : directEndpoint [5,3,3,3,2] [3,3,2,2,1,1,1,1,1,1] = (-43 : ℤ) := by
  decide +kernel

theorem node500880x521508 : directEndpoint [5,3,3,3,2,1,1,1] [3,3,3,2,2,1,1,1,1,1,1] = (-111 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],-15),([5,3,3,1,1,1,1,1],53),([5,3,3,3,2],-43)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x65188,node64656x65188,node42128x65188,by simp⟩

theorem node8136x8148 : directEndpoint [4,3,1,1,1,1,1,1] [3,2,2,1,1,1,1,1,1] = (-26 : ℤ) := by
  decide +kernel

theorem node5448x8148 : directEndpoint [4,3,2,2,2] [3,2,2,1,1,1,1,1,1] = (-21 : ℤ) := by
  decide +kernel

theorem node62792x65188 : directEndpoint [4,3,2,2,2,1,1,1] [3,3,2,2,1,1,1,1,1,1] = (-64 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1,1],17),([4,3,1,1,1,1,1,1],-26),([4,3,2,2,2],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7850x8148,node8136x8148,node5448x8148,by simp⟩

theorem node7696x8148 : directEndpoint [5,5,1,1,1] [3,2,2,1,1,1,1,1,1] = (-11 : ℤ) := by
  decide +kernel

theorem node65040x65188 : directEndpoint [5,5,1,1,1,1,1,1] [3,3,2,2,1,1,1,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],-26),([5,2,1,1,1,1,1,1],-21),([5,5,1,1,1],-11)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8148,node8144x8148,node7696x8148,by simp⟩

theorem node43536x65188 : directEndpoint [5,5,2,2,2] [3,3,2,2,1,1,1,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem node502288x521508 : directEndpoint [5,5,2,2,2,1,1,1] [3,3,3,2,2,1,1,1,1,1,1] = (63 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,1,1,1],-64),([5,2,2,2,2,1,1,1],-15),([5,5,1,1,1,1,1,1],-6),([5,5,2,2,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62792x65188,node62800x65188,node65040x65188,node43536x65188,by simp⟩

theorem node57872x65188 : directEndpoint [5,5,4,1,1] [3,3,2,2,1,1,1,1,1,1] = (-43 : ℤ) := by
  decide +kernel

theorem node516624x521508 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,3,2,2,1,1,1,1,1,1] = (-102 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],53),([5,5,1,1,1,1,1,1],-6),([5,5,4,1,1],-43)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65188,node65040x65188,node57872x65188,by simp⟩

theorem node336400x521508 : directEndpoint [5,5,4,3,2] [3,3,3,2,2,1,1,1,1,1,1] = (66 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-43),([5,5,2,2,2],20),([5,5,4,1,1],-43)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65188,node43536x65188,node57872x65188,by simp⟩

theorem node4006416x4172068 : directEndpoint [5,5,4,3,2,1,1,1] [3,3,3,3,2,2,1,1,1,1,1,1] = (216 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],-111),([5,5,2,2,2,1,1,1],63),([5,5,4,1,1,1,1,1],-102),([5,5,4,3,2],66)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x521508,node502288x521508,node516624x521508,node336400x521508,by simp⟩

theorem node65152x65188 : directEndpoint [8,2,1,1,1,1,1,1] [3,3,2,2,1,1,1,1,1,1] = (-42 : ℤ) := by
  decide +kernel

theorem node43648x65188 : directEndpoint [8,2,2,2,2] [3,3,2,2,1,1,1,1,1,1] = (-6 : ℤ) := by
  decide +kernel

theorem node502400x521508 : directEndpoint [8,2,2,2,2,1,1,1] [3,3,3,2,2,1,1,1,1,1,1] = (-63 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],-15),([8,2,1,1,1,1,1,1],-42),([8,2,2,2,2],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x65188,node65152x65188,node43648x65188,by simp⟩

theorem node58496x65188 : directEndpoint [8,3,3,1,1] [3,3,2,2,1,1,1,1,1,1] = (53 : ℤ) := by
  decide +kernel

theorem node517248x521508 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,3,2,2,1,1,1,1,1,1] = (148 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],53),([8,2,1,1,1,1,1,1],-42),([8,3,3,1,1],53)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65188,node65152x65188,node58496x65188,by simp⟩

theorem node337024x521508 : directEndpoint [8,3,3,3,2] [3,3,3,2,2,1,1,1,1,1,1] = (-102 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-43),([8,2,2,2,2],-6),([8,3,3,1,1],53)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65188,node43648x65188,node58496x65188,by simp⟩

theorem node4007040x4172068 : directEndpoint [8,3,3,3,2,1,1,1] [3,3,3,3,2,2,1,1,1,1,1,1] = (-424 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],-111),([8,2,2,2,2,1,1,1],-63),([8,3,3,1,1,1,1,1],148),([8,3,3,3,2],-102)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x521508,node502400x521508,node517248x521508,node337024x521508,by simp⟩

theorem node61568x65188 : directEndpoint [8,5,1,1,1] [3,3,2,2,1,1,1,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem node520320x521508 : directEndpoint [8,5,1,1,1,1,1,1] [3,3,3,2,2,1,1,1,1,1,1] = (-63 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1,1],-6),([8,2,1,1,1,1,1,1],-42),([8,5,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65040x65188,node65152x65188,node61568x65188,by simp⟩

theorem node53376x65188 : directEndpoint [8,5,2,1] [3,3,2,2,1,1,1,1,1,1] = (-64 : ℤ) := by
  decide +kernel

theorem node348288x521508 : directEndpoint [8,5,2,2,2] [3,3,3,2,2,1,1,1,1,1,1] = (63 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],20),([8,2,2,2,2],-6),([8,5,1,1,1],-15),([8,5,2,1],-64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x65188,node43648x65188,node61568x65188,node53376x65188,by simp⟩

theorem node4018304x4172068 : directEndpoint [8,5,2,2,2,1,1,1] [3,3,3,3,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,1,1,1],63),([8,2,2,2,2,1,1,1],-63),([8,5,1,1,1,1,1,1],-63),([8,5,2,2,2],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node502288x521508,node502400x521508,node520320x521508,node348288x521508,by simp⟩

theorem node462976x521508 : directEndpoint [8,5,4,1,1] [3,3,3,2,2,1,1,1,1,1,1] = (-111 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],-43),([8,3,3,1,1],53),([8,5,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65188,node58496x65188,node61568x65188,by simp⟩

theorem node4132992x4172068 : directEndpoint [8,5,4,1,1,1,1,1] [3,3,3,3,2,2,1,1,1,1,1,1] = (-424 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],-102),([8,3,3,1,1,1,1,1],148),([8,5,1,1,1,1,1,1],-63),([8,5,4,1,1],-111)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x521508,node517248x521508,node520320x521508,node462976x521508,by simp⟩

theorem node2691200x4172068 : directEndpoint [8,5,4,3,2] [3,3,3,3,2,2,1,1,1,1,1,1] = (216 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],66),([8,3,3,3,2],-102),([8,5,2,2,2],63),([8,5,4,1,1],-111)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x521508,node337024x521508,node348288x521508,node462976x521508,by simp⟩

theorem node32051328x33376548 : directEndpoint [8,5,4,3,2,1,1,1] [3,3,3,3,3,2,2,1,1,1,1,1,1] = (1280 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,1,1,1],216),([8,3,3,3,2,1,1,1],-424),([8,5,2,2,2,1,1,1],0),([8,5,4,1,1,1,1,1],-424),([8,5,4,3,2],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4006416x4172068,node4007040x4172068,node4018304x4172068,node4132992x4172068,node2691200x4172068,by simp⟩

theorem pass33376548 : sourceCheck [3,3,3,3,3,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node32051328x33376548]
  decide +kernel

theorem node7850x8164 : directEndpoint [2,2,2,2,2,1,1,1] [3,3,1,1,1,1,1,1,1] = (14 : ℤ) := by
  decide +kernel

theorem node8144x8164 : directEndpoint [5,2,1,1,1,1,1,1] [3,3,1,1,1,1,1,1,1] = (42 : ℤ) := by
  decide +kernel

theorem node5456x8164 : directEndpoint [5,2,2,2,2] [3,3,1,1,1,1,1,1,1] = (28 : ℤ) := by
  decide +kernel

theorem node62800x65316 : directEndpoint [5,2,2,2,2,1,1,1] [3,3,3,1,1,1,1,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1,1],14),([5,2,1,1,1,1,1,1],42),([5,2,2,2,2],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7850x8164,node8144x8164,node5456x8164,by simp⟩

theorem node64656x65316 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,3,1,1,1,1,1,1,1] = (-70 : ℤ) := by
  decide +kernel

theorem node42128x65316 : directEndpoint [5,3,3,3,2] [3,3,3,1,1,1,1,1,1,1] = (56 : ℤ) := by
  decide +kernel

theorem node500880x522532 : directEndpoint [5,3,3,3,2,1,1,1] [3,3,3,3,1,1,1,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],84),([5,3,3,1,1,1,1,1],-70),([5,3,3,3,2],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x65316,node64656x65316,node42128x65316,by simp⟩

theorem node8136x8164 : directEndpoint [4,3,1,1,1,1,1,1] [3,3,1,1,1,1,1,1,1] = (-14 : ℤ) := by
  decide +kernel

theorem node5448x8164 : directEndpoint [4,3,2,2,2] [3,3,1,1,1,1,1,1,1] = (48 : ℤ) := by
  decide +kernel

theorem node62792x65316 : directEndpoint [4,3,2,2,2,1,1,1] [3,3,3,1,1,1,1,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1,1],14),([4,3,1,1,1,1,1,1],-14),([4,3,2,2,2],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7850x8164,node8136x8164,node5448x8164,by simp⟩

theorem node7696x8164 : directEndpoint [5,5,1,1,1] [3,3,1,1,1,1,1,1,1] = (28 : ℤ) := by
  decide +kernel

theorem node65040x65316 : directEndpoint [5,5,1,1,1,1,1,1] [3,3,3,1,1,1,1,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],-14),([5,2,1,1,1,1,1,1],42),([5,5,1,1,1],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x8164,node8144x8164,node7696x8164,by simp⟩

theorem node43536x65316 : directEndpoint [5,5,2,2,2] [3,3,3,1,1,1,1,1,1,1] = (-40 : ℤ) := by
  decide +kernel

theorem node502288x522532 : directEndpoint [5,5,2,2,2,1,1,1] [3,3,3,3,1,1,1,1,1,1,1] = (108 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,1,1,1],20),([5,2,2,2,2,1,1,1],84),([5,5,1,1,1,1,1,1],84),([5,5,2,2,2],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62792x65316,node62800x65316,node65040x65316,node43536x65316,by simp⟩

theorem node57872x65316 : directEndpoint [5,5,4,1,1] [3,3,3,1,1,1,1,1,1,1] = (56 : ℤ) := by
  decide +kernel

theorem node516624x522532 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,3,3,1,1,1,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-70),([5,5,1,1,1,1,1,1],84),([5,5,4,1,1],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65316,node65040x65316,node57872x65316,by simp⟩

theorem node336400x522532 : directEndpoint [5,5,4,3,2] [3,3,3,3,1,1,1,1,1,1,1] = (-72 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],56),([5,5,2,2,2],-40),([5,5,4,1,1],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65316,node43536x65316,node57872x65316,by simp⟩

theorem node4006416x4180260 : directEndpoint [5,5,4,3,2,1,1,1] [3,3,3,3,3,1,1,1,1,1,1,1] = (-600 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],210),([5,5,2,2,2,1,1,1],108),([5,5,4,1,1,1,1,1],210),([5,5,4,3,2],-72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x522532,node502288x522532,node516624x522532,node336400x522532,by simp⟩

theorem node65152x65316 : directEndpoint [8,2,1,1,1,1,1,1] [3,3,3,1,1,1,1,1,1,1] = (84 : ℤ) := by
  decide +kernel

theorem node43648x65316 : directEndpoint [8,2,2,2,2] [3,3,3,1,1,1,1,1,1,1] = (84 : ℤ) := by
  decide +kernel

theorem node502400x522532 : directEndpoint [8,2,2,2,2,1,1,1] [3,3,3,3,1,1,1,1,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],84),([8,2,1,1,1,1,1,1],84),([8,2,2,2,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x65316,node65152x65316,node43648x65316,by simp⟩

theorem node58496x65316 : directEndpoint [8,3,3,1,1] [3,3,3,1,1,1,1,1,1,1] = (-70 : ℤ) := by
  decide +kernel

theorem node517248x522532 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,3,3,1,1,1,1,1,1,1] = (-224 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-70),([8,2,1,1,1,1,1,1],84),([8,3,3,1,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x65316,node65152x65316,node58496x65316,by simp⟩

theorem node337024x522532 : directEndpoint [8,3,3,3,2] [3,3,3,3,1,1,1,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],56),([8,2,2,2,2],84),([8,3,3,1,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65316,node43648x65316,node58496x65316,by simp⟩

theorem node4007040x4180260 : directEndpoint [8,3,3,3,2,1,1,1] [3,3,3,3,3,1,1,1,1,1,1,1] = (896 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],210),([8,2,2,2,2,1,1,1],252),([8,3,3,1,1,1,1,1],-224),([8,3,3,3,2],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x522532,node502400x522532,node517248x522532,node337024x522532,by simp⟩

theorem node61568x65316 : directEndpoint [8,5,1,1,1] [3,3,3,1,1,1,1,1,1,1] = (84 : ℤ) := by
  decide +kernel

theorem node520320x522532 : directEndpoint [8,5,1,1,1,1,1,1] [3,3,3,3,1,1,1,1,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1,1],84),([8,2,1,1,1,1,1,1],84),([8,5,1,1,1],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65040x65316,node65152x65316,node61568x65316,by simp⟩

theorem node53376x65316 : directEndpoint [8,5,2,1] [3,3,3,1,1,1,1,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem node348288x522532 : directEndpoint [8,5,2,2,2] [3,3,3,3,1,1,1,1,1,1,1] = (108 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],-40),([8,2,2,2,2],84),([8,5,1,1,1],84),([8,5,2,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x65316,node43648x65316,node61568x65316,node53376x65316,by simp⟩

theorem node4018304x4180260 : directEndpoint [8,5,2,2,2,1,1,1] [3,3,3,3,3,1,1,1,1,1,1,1] = (720 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,1,1,1],108),([8,2,2,2,2,1,1,1],252),([8,5,1,1,1,1,1,1],252),([8,5,2,2,2],108)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node502288x522532,node502400x522532,node520320x522532,node348288x522532,by simp⟩

theorem node462976x522532 : directEndpoint [8,5,4,1,1] [3,3,3,3,1,1,1,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],56),([8,3,3,1,1],-70),([8,5,1,1,1],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65316,node58496x65316,node61568x65316,by simp⟩

theorem node4132992x4180260 : directEndpoint [8,5,4,1,1,1,1,1] [3,3,3,3,3,1,1,1,1,1,1,1] = (896 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],210),([8,3,3,1,1,1,1,1],-224),([8,5,1,1,1,1,1,1],252),([8,5,4,1,1],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x522532,node517248x522532,node520320x522532,node462976x522532,by simp⟩

theorem node2691200x4180260 : directEndpoint [8,5,4,3,2] [3,3,3,3,3,1,1,1,1,1,1,1] = (-600 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-72),([8,3,3,3,2],210),([8,5,2,2,2],108),([8,5,4,1,1],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x522532,node337024x522532,node348288x522532,node462976x522532,by simp⟩

theorem node32051328x33442084 : directEndpoint [8,5,4,3,2,1,1,1] [3,3,3,3,3,3,1,1,1,1,1,1,1] = (-3712 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,1,1,1],-600),([8,3,3,3,2,1,1,1],896),([8,5,2,2,2,1,1,1],720),([8,5,4,1,1,1,1,1],896),([8,5,4,3,2],-600)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4006416x4180260,node4007040x4180260,node4018304x4180260,node4132992x4180260,node2691200x4180260,by simp⟩

theorem pass33442084 : sourceCheck [3,3,3,3,3,3,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node32051328x33442084]
  decide +kernel

theorem node7850x7844 : directEndpoint [2,2,2,2,2,1,1,1] [3,3,2,2,1,1,1] = (2 : ℤ) := by
  decide +kernel

theorem node8144x7844 : directEndpoint [5,2,1,1,1,1,1,1] [3,3,2,2,1,1,1] = (6 : ℤ) := by
  decide +kernel

theorem node5456x7844 : directEndpoint [5,2,2,2,2] [3,3,2,2,1,1,1] = (4 : ℤ) := by
  decide +kernel

theorem node62800x62756 : directEndpoint [5,2,2,2,2,1,1,1] [3,3,3,2,2,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1,1],2),([5,2,1,1,1,1,1,1],6),([5,2,2,2,2],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7850x7844,node8144x7844,node5456x7844,by simp⟩

theorem node64656x62756 : directEndpoint [5,3,3,1,1,1,1,1] [3,3,3,2,2,1,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem node42128x62756 : directEndpoint [5,3,3,3,2] [3,3,3,2,2,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem node500880x502052 : directEndpoint [5,3,3,3,2,1,1,1] [3,3,3,3,2,2,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],12),([5,3,3,1,1,1,1,1],-10),([5,3,3,3,2],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x62756,node64656x62756,node42128x62756,by simp⟩

theorem node8136x7844 : directEndpoint [4,3,1,1,1,1,1,1] [3,3,2,2,1,1,1] = (-2 : ℤ) := by
  decide +kernel

theorem node5448x7844 : directEndpoint [4,3,2,2,2] [3,3,2,2,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node62792x62756 : directEndpoint [4,3,2,2,2,1,1,1] [3,3,3,2,2,1,1,1] = (-4 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,1,1,1],2),([4,3,1,1,1,1,1,1],-2),([4,3,2,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7850x7844,node8136x7844,node5448x7844,by simp⟩

theorem node7696x7844 : directEndpoint [5,5,1,1,1] [3,3,2,2,1,1,1] = (4 : ℤ) := by
  decide +kernel

theorem node65040x62756 : directEndpoint [5,5,1,1,1,1,1,1] [3,3,3,2,2,1,1,1] = (12 : ℤ) := by
  refine certified_endpoint [([4,3,1,1,1,1,1,1],-2),([5,2,1,1,1,1,1,1],6),([5,5,1,1,1],4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node8136x7844,node8144x7844,node7696x7844,by simp⟩

theorem node43536x62756 : directEndpoint [5,5,2,2,2] [3,3,3,2,2,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem node502288x502052 : directEndpoint [5,5,2,2,2,1,1,1] [3,3,3,3,2,2,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([4,3,2,2,2,1,1,1],-4),([5,2,2,2,2,1,1,1],12),([5,5,1,1,1,1,1,1],12),([5,5,2,2,2],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62792x62756,node62800x62756,node65040x62756,node43536x62756,by simp⟩

theorem node57872x62756 : directEndpoint [5,5,4,1,1] [3,3,3,2,2,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem node516624x502052 : directEndpoint [5,5,4,1,1,1,1,1] [3,3,3,3,2,2,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-10),([5,5,1,1,1,1,1,1],12),([5,5,4,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x62756,node65040x62756,node57872x62756,by simp⟩

theorem node336400x502052 : directEndpoint [5,5,4,3,2] [3,3,3,3,2,2,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],8),([5,5,2,2,2],8),([5,5,4,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x62756,node43536x62756,node57872x62756,by simp⟩

theorem node4006416x4016420 : directEndpoint [5,5,4,3,2,1,1,1] [3,3,3,3,3,2,2,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],30),([5,5,2,2,2,1,1,1],36),([5,5,4,1,1,1,1,1],30),([5,5,4,3,2],-24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x502052,node502288x502052,node516624x502052,node336400x502052,by simp⟩

theorem node65152x62756 : directEndpoint [8,2,1,1,1,1,1,1] [3,3,3,2,2,1,1,1] = (12 : ℤ) := by
  decide +kernel

theorem node43648x62756 : directEndpoint [8,2,2,2,2] [3,3,3,2,2,1,1,1] = (12 : ℤ) := by
  decide +kernel

theorem node502400x502052 : directEndpoint [8,2,2,2,2,1,1,1] [3,3,3,3,2,2,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,1,1,1],12),([8,2,1,1,1,1,1,1],12),([8,2,2,2,2],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62800x62756,node65152x62756,node43648x62756,by simp⟩

theorem node58496x62756 : directEndpoint [8,3,3,1,1] [3,3,3,2,2,1,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem node517248x502052 : directEndpoint [8,3,3,1,1,1,1,1] [3,3,3,3,2,2,1,1,1] = (-32 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1,1],-10),([8,2,1,1,1,1,1,1],12),([8,3,3,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64656x62756,node65152x62756,node58496x62756,by simp⟩

theorem node337024x502052 : directEndpoint [8,3,3,3,2] [3,3,3,3,2,2,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],8),([8,2,2,2,2],12),([8,3,3,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x62756,node43648x62756,node58496x62756,by simp⟩

theorem node4007040x4016420 : directEndpoint [8,3,3,3,2,1,1,1] [3,3,3,3,3,2,2,1,1,1] = (128 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,1,1,1],30),([8,2,2,2,2,1,1,1],36),([8,3,3,1,1,1,1,1],-32),([8,3,3,3,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node500880x502052,node502400x502052,node517248x502052,node337024x502052,by simp⟩

theorem node61568x62756 : directEndpoint [8,5,1,1,1] [3,3,3,2,2,1,1,1] = (12 : ℤ) := by
  decide +kernel

theorem node520320x502052 : directEndpoint [8,5,1,1,1,1,1,1] [3,3,3,3,2,2,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1,1,1,1],12),([8,2,1,1,1,1,1,1],12),([8,5,1,1,1],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node65040x62756,node65152x62756,node61568x62756,by simp⟩

theorem node53376x62756 : directEndpoint [8,5,2,1] [3,3,3,2,2,1,1,1] = (-4 : ℤ) := by
  decide +kernel

theorem node348288x502052 : directEndpoint [8,5,2,2,2] [3,3,3,3,2,2,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2],8),([8,2,2,2,2],12),([8,5,1,1,1],12),([8,5,2,1],-4)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node43536x62756,node43648x62756,node61568x62756,node53376x62756,by simp⟩

theorem node4018304x4016420 : directEndpoint [8,5,2,2,2,1,1,1] [3,3,3,3,3,2,2,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([5,5,2,2,2,1,1,1],36),([8,2,2,2,2,1,1,1],36),([8,5,1,1,1,1,1,1],36),([8,5,2,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node502288x502052,node502400x502052,node520320x502052,node348288x502052,by simp⟩

theorem node462976x502052 : directEndpoint [8,5,4,1,1] [3,3,3,3,2,2,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],8),([8,3,3,1,1],-10),([8,5,1,1,1],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x62756,node58496x62756,node61568x62756,by simp⟩

theorem node4132992x4016420 : directEndpoint [8,5,4,1,1,1,1,1] [3,3,3,3,3,2,2,1,1,1] = (128 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1,1,1,1],30),([8,3,3,1,1,1,1,1],-32),([8,5,1,1,1,1,1,1],36),([8,5,4,1,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node516624x502052,node517248x502052,node520320x502052,node462976x502052,by simp⟩

theorem node2691200x4016420 : directEndpoint [8,5,4,3,2] [3,3,3,3,3,2,2,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2],-24),([8,3,3,3,2],30),([8,5,2,2,2],36),([8,5,4,1,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node336400x502052,node337024x502052,node348288x502052,node462976x502052,by simp⟩

theorem node32051328x32131364 : directEndpoint [8,5,4,3,2,1,1,1] [3,3,3,3,3,3,2,2,1,1,1] = (-640 : ℤ) := by
  refine certified_endpoint [([5,5,4,3,2,1,1,1],-120),([8,3,3,3,2,1,1,1],128),([8,5,2,2,2,1,1,1],144),([8,5,4,1,1,1,1,1],128),([8,5,4,3,2],-120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node4006416x4016420,node4007040x4016420,node4018304x4016420,node4132992x4016420,node2691200x4016420,by simp⟩

theorem pass32131364 : sourceCheck [3,3,3,3,3,3,2,2,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node32051328x32131364]
  decide +kernel

#print axioms pass32131364
end
end KiwiLean.S0047.FiniteAtlas25
