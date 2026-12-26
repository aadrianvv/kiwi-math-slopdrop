import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas26Data
import KiwiLean.S0047.FiniteAtlas26Tree10

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas26
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node13584x16362 : directEndpoint [5,4,2,2,1] [2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node62736x65450 : directEndpoint [5,4,2,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (256 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,1,1,1],256),([5,4,1,1,1,1,1],0),([5,4,2,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15696x16362,node16144x16362,node13584x16362,by simp⟩

theorem node218384x261802 : directEndpoint [5,4,2,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-640 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],-384),([5,4,2,2,1,1,1],256)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x65450,node62736x65450,by simp⟩

theorem node51472x65450 : directEndpoint [5,4,3,3,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-128 : ℤ) := by
  decide +kernel

theorem node248080x261802 : directEndpoint [5,4,3,3,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,1,1,1],256),([5,4,3,1,1,1,1],128),([5,4,3,3,1],-128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62736x65450,node63760x65450,node51472x65450,by simp⟩

theorem node870672x1047210 : directEndpoint [5,4,3,3,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (640 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1],-640),([5,4,3,3,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218384x261802,node248080x261802,by simp⟩

theorem node53520x65450 : directEndpoint [5,4,4,2,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-128 : ℤ) := by
  decide +kernel

theorem node250128x261802 : directEndpoint [5,4,4,2,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (960 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,1,1,1],-576),([5,4,2,2,1,1,1],256),([5,4,4,2,1],-128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62608x65450,node62736x65450,node53520x65450,by simp⟩

theorem node872720x1047210 : directEndpoint [5,4,4,2,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-2880 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,2,1],1280),([5,4,2,2,2,2,1],-640),([5,4,4,2,1,1,1],960)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218256x261802,node218384x261802,node250128x261802,by simp⟩

theorem node200976x261802 : directEndpoint [5,4,4,4,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,1],-128),([5,4,4,2,1],-128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51472x65450,node53520x65450,by simp⟩

theorem node987408x1047210 : directEndpoint [5,4,4,4,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (960 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,1,1,1],0),([5,4,4,2,1,1,1],960),([5,4,4,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node248080x261802,node250128x261802,node200976x261802,by simp⟩

theorem node3477776x4188842 : directEndpoint [5,4,4,4,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-4480 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2,2,1],640),([5,4,4,2,2,2,1],-2880),([5,4,4,4,1,1,1],960)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node870672x1047210,node872720x1047210,node987408x1047210,by simp⟩

theorem node54336x65450 : directEndpoint [7,4,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (256 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,1],0),([7,2,2,2,1],0),([7,4,1,1,1],-256)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13584x16362,node13632x16362,node15424x16362,by simp⟩

theorem node205888x261802 : directEndpoint [7,4,3,3,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-960 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,1],-128),([7,4,2,2,1],256),([7,4,3,1,1],-576)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51472x65450,node54336x65450,node58432x65450,by simp⟩

theorem node214080x261802 : directEndpoint [7,4,4,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,4,4,2,1],-128),([7,3,3,2,1],128),([7,4,2,2,1],256)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node53520x65450,node53824x65450,node54336x65450,by simp⟩

theorem node803904x1047210 : directEndpoint [7,4,4,4,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (960 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,1],0),([7,4,3,3,1],-960),([7,4,4,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node200976x261802,node205888x261802,node214080x261802,by simp⟩

theorem node217152x261802 : directEndpoint [7,6,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (640 : ℤ) := by
  refine certified_endpoint [([7,4,2,2,1],256),([7,6,1,1,1],-384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54336x65450,node61504x65450,by simp⟩

theorem node823360x1047210 : directEndpoint [7,6,3,3,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-2880 : ℤ) := by
  refine certified_endpoint [([7,4,3,3,1],-960),([7,6,2,2,1],640),([7,6,3,1,1],-1280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205888x261802,node217152x261802,node233536x261802,by simp⟩

theorem node856128x1047210 : directEndpoint [7,6,4,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (640 : ℤ) := by
  refine certified_endpoint [([7,4,4,2,1],0),([7,6,2,2,1],640)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node214080x261802,node217152x261802,by simp⟩

theorem node3215424x4188842 : directEndpoint [7,6,4,4,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (4480 : ℤ) := by
  refine certified_endpoint [([7,4,4,4,1],960),([7,6,3,3,1],-2880),([7,6,4,2,1],640)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node803904x1047210,node823360x1047210,node856128x1047210,by simp⟩

theorem node55644224x67021480 : directEndpoint [7,6,4,4,2,2,1] [4,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (8960 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2,2,1],-4480),([7,6,4,4,1],4480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3477776x4188842,node3215424x4188842,by simp⟩

theorem pass67021480 : sourceCheck [4,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67021480]
  decide +kernel

theorem node1700x2046 : directEndpoint [3,3,2,2,1] [2,1,1,1,1,1,1,1,1,1] = (-162 : ℤ) := by
  decide +kernel

theorem node7844x8186 : directEndpoint [3,3,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (350 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1],-69),([3,3,1,1,1,1,1],-119),([3,3,2,2,1],-162)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1962x2046,node2020x2046,node1700x2046,by simp⟩

theorem node27300x32746 : directEndpoint [3,3,2,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-419 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1],69),([3,3,2,2,1,1,1],350)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6826x8186,node7844x8186,by simp⟩

theorem node6436x8186 : directEndpoint [3,3,3,3,1] [2,2,1,1,1,1,1,1,1,1,1] = (78 : ℤ) := by
  decide +kernel

theorem node31012x32746 : directEndpoint [3,3,3,3,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-273 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1],350),([3,3,3,1,1,1,1],155),([3,3,3,3,1],78)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7844x8186,node7972x8186,node6436x8186,by simp⟩

theorem node108836x130986 : directEndpoint [3,3,3,3,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (692 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1],-419),([3,3,3,3,1,1,1],-273)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27300x32746,node31012x32746,by simp⟩

theorem node6800x8186 : directEndpoint [5,3,2,2,1] [2,2,1,1,1,1,1,1,1,1,1] = (-190 : ℤ) := by
  decide +kernel

theorem node31376x32746 : directEndpoint [5,3,2,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (729 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1],350),([5,3,1,1,1,1,1],-189),([5,3,2,2,1],-190)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7844x8186,node8080x8186,node6800x8186,by simp⟩

theorem node109200x130986 : directEndpoint [5,3,2,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-1148 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1],-419),([5,3,2,2,1,1,1],729)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27300x32746,node31376x32746,by simp⟩

theorem node25744x32746 : directEndpoint [5,3,3,3,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (156 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1],78),([5,3,2,2,1],-190),([5,3,3,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6436x8186,node6800x8186,node7312x8186,by simp⟩

theorem node124048x130986 : directEndpoint [5,3,3,3,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-960 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1],-273),([5,3,2,2,1,1,1],729),([5,3,3,1,1,1,1],198),([5,3,3,3,1],156)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31012x32746,node31376x32746,node31888x32746,node25744x32746,by simp⟩

theorem node435344x523946 : directEndpoint [5,3,3,3,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (2800 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1],692),([5,3,2,2,2,2,1],-1148),([5,3,3,3,1,1,1],-960)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108836x130986,node109200x130986,node124048x130986,by simp⟩

theorem node436496x523946 : directEndpoint [5,4,3,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node7440x8186 : directEndpoint [5,4,2,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-190 : ℤ) := by
  decide +kernel

theorem node5392x8186 : directEndpoint [5,4,2,2] [2,2,1,1,1,1,1,1,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem node21776x32746 : directEndpoint [5,4,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (185 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],-35),([5,4,2,1,1],-190),([5,4,2,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8186,node7440x8186,node5392x8186,by simp⟩

theorem node18704x32746 : directEndpoint [5,4,3,3] [2,2,2,1,1,1,1,1,1,1,1,1] = (117 : ℤ) := by
  decide +kernel

theorem node84240x130986 : directEndpoint [5,4,3,3,2] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-68 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],185),([5,4,3,3],117)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x32746,node18704x32746,by simp⟩

theorem node4368x8186 : directEndpoint [5,4,4] [2,2,1,1,1,1,1,1,1,1,1] = (78 : ℤ) := by
  decide +kernel

theorem node28944x32746 : directEndpoint [5,4,4,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-156 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],-112),([5,4,2,1,1],-190),([5,4,4],78)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8186,node7440x8186,node4368x8186,by simp⟩

theorem node20752x32746 : directEndpoint [5,4,4,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (81 : ℤ) := by
  refine certified_endpoint [([5,3,3,2],27),([5,4,2,2],30),([5,4,4],78)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5264x8186,node5392x8186,node4368x8186,by simp⟩

theorem node86288x130986 : directEndpoint [5,4,4,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (128 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],294),([5,4,2,2,2],185),([5,4,4,1,1],-156),([5,4,4,2],81)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x32746,node21776x32746,node28944x32746,node20752x32746,by simp⟩

theorem node69904x130986 : directEndpoint [5,4,4,4] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-36 : ℤ) := by
  refine certified_endpoint [([5,4,3,3],117),([5,4,4,2],81)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18704x32746,node20752x32746,by simp⟩

theorem node332048x523946 : directEndpoint [5,4,4,4,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (160 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2],-68),([5,4,4,2,2],128),([5,4,4,4],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84240x130986,node86288x130986,node69904x130986,by simp⟩

theorem node3477776x4191572 : directEndpoint [5,4,4,4,2,2,1] [3,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (2640 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1],2800),([5,4,3,2,2,2,1],0),([5,4,4,4,2],160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435344x523946,node436496x523946,node332048x523946,by simp⟩

theorem node6792x8186 : directEndpoint [4,4,2,2,1] [2,2,1,1,1,1,1,1,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem node25736x32746 : directEndpoint [4,4,3,3,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-81 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1],78),([4,4,2,2,1],30),([4,4,3,1,1],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6436x8186,node6792x8186,node7304x8186,by simp⟩

theorem node26760x32746 : directEndpoint [4,4,4,2,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-117 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,1],147),([4,4,2,2,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6728x8186,node6792x8186,by simp⟩

theorem node100488x130986 : directEndpoint [4,4,4,4,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-36 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1],-81),([4,4,4,2,1],-117)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25736x32746,node26760x32746,by simp⟩

theorem node27152x32746 : directEndpoint [5,5,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-185 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1],30),([5,3,2,2,1],-190),([5,5,1,1,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6792x8186,node6800x8186,node7696x8186,by simp⟩

theorem node102928x130986 : directEndpoint [5,5,3,3,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (128 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1],-81),([5,3,3,3,1],156),([5,5,2,2,1],-185),([5,5,3,1,1],-294)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25736x32746,node25744x32746,node27152x32746,node29200x32746,by simp⟩

theorem node107024x130986 : directEndpoint [5,5,4,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-68 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,1],-117),([5,5,2,2,1],-185)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node26760x32746,node27152x32746,by simp⟩

theorem node401936x523946 : directEndpoint [5,5,4,4,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-160 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,1],-36),([5,5,3,3,1],128),([5,5,4,2,1],-68)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node100488x130986,node102928x130986,node107024x130986,by simp⟩

theorem node430144x523946 : directEndpoint [7,6,3,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node5184x8186 : directEndpoint [7,4,2] [2,2,1,1,1,1,1,1,1,1,1] = (350 : ℤ) := by
  decide +kernel

theorem node29760x32746 : directEndpoint [7,4,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-729 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1],-190),([7,2,2,1,1],-189),([7,4,2],350)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7440x8186,node7488x8186,node5184x8186,by simp⟩

theorem node17472x32746 : directEndpoint [7,4,4] [2,2,2,1,1,1,1,1,1,1,1,1] = (273 : ℤ) := by
  decide +kernel

theorem node115776x130986 : directEndpoint [7,4,4,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-960 : ℤ) := by
  refine certified_endpoint [([5,4,4,1,1],-156),([7,3,3,1,1],-198),([7,4,2,1,1],-729),([7,4,4],273)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node28944x32746,node29248x32746,node29760x32746,node17472x32746,by simp⟩

theorem node20544x32746 : directEndpoint [7,6,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (419 : ℤ) := by
  decide +kernel

theorem node118848x130986 : directEndpoint [7,6,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-1148 : ℤ) := by
  refine certified_endpoint [([7,4,2,1,1],-729),([7,6,2],419)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29760x32746,node20544x32746,by simp⟩

theorem node69696x130986 : directEndpoint [7,6,4] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (692 : ℤ) := by
  refine certified_endpoint [([7,4,4],273),([7,6,2],419)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node17472x32746,node20544x32746,by simp⟩

theorem node462912x523946 : directEndpoint [7,6,4,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-2800 : ℤ) := by
  refine certified_endpoint [([7,4,4,1,1],-960),([7,6,2,1,1],-1148),([7,6,4],692)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node115776x130986,node118848x130986,node69696x130986,by simp⟩

theorem node3215424x4191572 : directEndpoint [7,6,4,4,1] [3,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-2640 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,1],-160),([7,6,3,2,1],0),([7,6,4,1,1],-2800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node401936x523946,node430144x523946,node462912x523946,by simp⟩

theorem node55644224x67065160 : directEndpoint [7,6,4,4,2,2,1] [4,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-5280 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2,2,1],2640),([7,6,4,4,1],-2640)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3477776x4191572,node3215424x4191572,by simp⟩

theorem pass67065160 : sourceCheck [4,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67065160]
  decide +kernel

theorem node1700x2026 : directEndpoint [3,3,2,2,1] [2,2,2,1,1,1,1,1] = (-6 : ℤ) := by
  decide +kernel

theorem node7844x8106 : directEndpoint [3,3,2,2,1,1,1] [2,2,2,2,1,1,1,1,1] = (22 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,1,1,1],-13),([3,3,1,1,1,1,1],-3),([3,3,2,2,1],-6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1962x2026,node2020x2026,node1700x2026,by simp⟩

theorem node27300x32426 : directEndpoint [3,3,2,2,2,2,1] [2,2,2,2,2,1,1,1,1,1] = (-35 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1],13),([3,3,2,2,1,1,1],22)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6826x8106,node7844x8106,by simp⟩

theorem node6436x8106 : directEndpoint [3,3,3,3,1] [2,2,2,2,1,1,1,1,1] = (-2 : ℤ) := by
  decide +kernel

theorem node31012x32426 : directEndpoint [3,3,3,3,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-5 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1],22),([3,3,3,1,1,1,1],15),([3,3,3,3,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7844x8106,node7972x8106,node6436x8106,by simp⟩

theorem node108836x129706 : directEndpoint [3,3,3,3,2,2,1] [2,2,2,2,2,2,1,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1],-35),([3,3,3,3,1,1,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27300x32426,node31012x32426,by simp⟩

theorem node6800x8106 : directEndpoint [5,3,2,2,1] [2,2,2,2,1,1,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem node31376x32426 : directEndpoint [5,3,2,2,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-15 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,1,1,1],22),([5,3,1,1,1,1,1],27),([5,3,2,2,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7844x8106,node8080x8106,node6800x8106,by simp⟩

theorem node109200x129706 : directEndpoint [5,3,2,2,2,2,1] [2,2,2,2,2,2,1,1,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([3,3,2,2,2,2,1],-35),([5,3,2,2,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node27300x32426,node31376x32426,by simp⟩

theorem node25744x32426 : directEndpoint [5,3,3,3,1] [2,2,2,2,2,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1],-2),([5,3,2,2,1],10),([5,3,3,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6436x8106,node6800x8106,node7312x8106,by simp⟩

theorem node124048x129706 : directEndpoint [5,3,3,3,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (200 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1,1,1],-5),([5,3,2,2,1,1,1],-15),([5,3,3,1,1,1,1],130),([5,3,3,3,1],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31012x32426,node31376x32426,node31888x32426,node25744x32426,by simp⟩

theorem node435344x518826 : directEndpoint [5,3,3,3,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2,2,1],40),([5,3,2,2,2,2,1],-20),([5,3,3,3,1,1,1],200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node108836x129706,node109200x129706,node124048x129706,by simp⟩

theorem node436496x518826 : directEndpoint [5,4,3,2,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node7440x8106 : directEndpoint [5,4,2,1,1] [2,2,2,2,1,1,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem node5392x8106 : directEndpoint [5,4,2,2] [2,2,2,2,1,1,1,1,1] = (38 : ℤ) := by
  decide +kernel

theorem node21776x32426 : directEndpoint [5,4,2,2,2] [2,2,2,2,2,1,1,1,1,1] = (25 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],-3),([5,4,2,1,1],10),([5,4,2,2],38)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8106,node7440x8106,node5392x8106,by simp⟩

theorem node18704x32426 : directEndpoint [5,4,3,3] [2,2,2,2,2,1,1,1,1,1] = (-55 : ℤ) := by
  decide +kernel

theorem node84240x129706 : directEndpoint [5,4,3,3,2] [2,2,2,2,2,2,1,1,1,1,1] = (-80 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2],25),([5,4,3,3],-55)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21776x32426,node18704x32426,by simp⟩

theorem node4368x8106 : directEndpoint [5,4,4] [2,2,2,2,1,1,1,1,1] = (-2 : ℤ) := by
  decide +kernel

theorem node28944x32426 : directEndpoint [5,4,4,1,1] [2,2,2,2,2,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],-48),([5,4,2,1,1],10),([5,4,4],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8106,node7440x8106,node4368x8106,by simp⟩

theorem node20752x32426 : directEndpoint [5,4,4,2] [2,2,2,2,2,1,1,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([5,3,3,2],-9),([5,4,2,2],38),([5,4,4],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5264x8106,node5392x8106,node4368x8106,by simp⟩

theorem node86288x129706 : directEndpoint [5,4,4,2,2] [2,2,2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2],50),([5,4,2,2,2],25),([5,4,4,1,1],60),([5,4,4,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node21648x32426,node21776x32426,node28944x32426,node20752x32426,by simp⟩

theorem node69904x129706 : directEndpoint [5,4,4,4] [2,2,2,2,2,2,1,1,1,1,1] = (100 : ℤ) := by
  refine certified_endpoint [([5,4,3,3],-55),([5,4,4,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node18704x32426,node20752x32426,by simp⟩

theorem node332048x518826 : directEndpoint [5,4,4,4,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2],-80),([5,4,4,2,2],-40),([5,4,4,4],100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node84240x129706,node86288x129706,node69904x129706,by simp⟩

theorem node3477776x4150612 : directEndpoint [5,4,4,4,2,2,1] [3,2,2,2,2,2,2,2,1,1,1,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1],-140),([5,4,3,2,2,2,1],0),([5,4,4,4,2],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435344x518826,node436496x518826,node332048x518826,by simp⟩

theorem node6792x8106 : directEndpoint [4,4,2,2,1] [2,2,2,2,1,1,1,1,1] = (38 : ℤ) := by
  decide +kernel

theorem node25736x32426 : directEndpoint [4,4,3,3,1] [2,2,2,2,2,1,1,1,1,1] = (-45 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,1],-2),([4,4,2,2,1],38),([4,4,3,1,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6436x8106,node6792x8106,node7304x8106,by simp⟩

theorem node26760x32426 : directEndpoint [4,4,4,2,1] [2,2,2,2,2,1,1,1,1,1] = (55 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,1],-17),([4,4,2,2,1],38)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6728x8106,node6792x8106,by simp⟩

theorem node100488x129706 : directEndpoint [4,4,4,4,1] [2,2,2,2,2,2,1,1,1,1,1] = (100 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1],-45),([4,4,4,2,1],55)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25736x32426,node26760x32426,by simp⟩

theorem node27152x32426 : directEndpoint [5,5,2,2,1] [2,2,2,2,2,1,1,1,1,1] = (-25 : ℤ) := by
  refine certified_endpoint [([4,4,2,2,1],38),([5,3,2,2,1],10),([5,5,1,1,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6792x8106,node6800x8106,node7696x8106,by simp⟩

theorem node102928x129706 : directEndpoint [5,5,3,3,1] [2,2,2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([4,4,3,3,1],-45),([5,3,3,3,1],-60),([5,5,2,2,1],-25),([5,5,3,1,1],-50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25736x32426,node25744x32426,node27152x32426,node29200x32426,by simp⟩

theorem node107024x129706 : directEndpoint [5,5,4,2,1] [2,2,2,2,2,2,1,1,1,1,1] = (-80 : ℤ) := by
  refine certified_endpoint [([4,4,4,2,1],55),([5,5,2,2,1],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node26760x32426,node27152x32426,by simp⟩

theorem node401936x518826 : directEndpoint [5,5,4,4,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([4,4,4,4,1],100),([5,5,3,3,1],-40),([5,5,4,2,1],-80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node100488x129706,node102928x129706,node107024x129706,by simp⟩

theorem node430144x518826 : directEndpoint [7,6,3,2,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node5184x8106 : directEndpoint [7,4,2] [2,2,2,2,1,1,1,1,1] = (22 : ℤ) := by
  decide +kernel

theorem node29760x32426 : directEndpoint [7,4,2,1,1] [2,2,2,2,2,1,1,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([5,4,2,1,1],10),([7,2,2,1,1],27),([7,4,2],22)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7440x8106,node7488x8106,node5184x8106,by simp⟩

theorem node17472x32426 : directEndpoint [7,4,4] [2,2,2,2,2,1,1,1,1,1] = (5 : ℤ) := by
  decide +kernel

theorem node115776x129706 : directEndpoint [7,4,4,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (200 : ℤ) := by
  refine certified_endpoint [([5,4,4,1,1],60),([7,3,3,1,1],-130),([7,4,2,1,1],15),([7,4,4],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node28944x32426,node29248x32426,node29760x32426,node17472x32426,by simp⟩

theorem node20544x32426 : directEndpoint [7,6,2] [2,2,2,2,2,1,1,1,1,1] = (35 : ℤ) := by
  decide +kernel

theorem node118848x129706 : directEndpoint [7,6,2,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([7,4,2,1,1],15),([7,6,2],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29760x32426,node20544x32426,by simp⟩

theorem node69696x129706 : directEndpoint [7,6,4] [2,2,2,2,2,2,1,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([7,4,4],5),([7,6,2],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node17472x32426,node20544x32426,by simp⟩

theorem node462912x518826 : directEndpoint [7,6,4,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([7,4,4,1,1],200),([7,6,2,1,1],-20),([7,6,4],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node115776x129706,node118848x129706,node69696x129706,by simp⟩

theorem node3215424x4150612 : directEndpoint [7,6,4,4,1] [3,2,2,2,2,2,2,2,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,1],-140),([7,6,3,2,1],0),([7,6,4,1,1],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node401936x518826,node430144x518826,node462912x518826,by simp⟩

theorem node55644224x66409800 : directEndpoint [7,6,4,4,2,2,1] [4,3,2,2,2,2,2,2,2,1,1,1,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2,2,1],-280),([7,6,4,4,1],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3477776x4150612,node3215424x4150612,by simp⟩

theorem pass66409800 : sourceCheck [4,3,2,2,2,2,2,2,2,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x66409800]
  decide +kernel

theorem node10532x16378 : directEndpoint [3,3,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (198 : ℤ) := by
  decide +kernel

theorem node10896x16378 : directEndpoint [5,3,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (-105 : ℤ) := by
  decide +kernel

theorem node9360x16378 : directEndpoint [5,3,3,3] [2,2,1,1,1,1,1,1,1,1,1,1] = (75 : ℤ) := by
  decide +kernel

theorem node42128x65514 : directEndpoint [5,3,3,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (378 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],198),([5,3,2,2,2],-105),([5,3,3,3],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16378,node10896x16378,node9360x16378,by simp⟩

theorem node435344x524116 : directEndpoint [5,3,3,3,2,2,1] [3,2,2,2,1,1,1,1,1,1,1,1,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],448),([5,3,3,3,2],378)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x65514,node42128x65514,by simp⟩

theorem node43280x65514 : directEndpoint [5,4,3,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (416 : ℤ) := by
  decide +kernel

theorem node436496x524116 : directEndpoint [5,4,3,2,2,2,1] [3,2,2,2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,2,1],-1184),([5,2,2,2,2,2,1],448),([5,4,3,1,1,1,1],-320),([5,4,3,2,2],416)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54564x65514,node54608x65514,node63760x65514,node43280x65514,by simp⟩

theorem node332048x524116 : directEndpoint [5,4,4,4,2] [3,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-38 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],378),([5,4,3,2,2],416)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65514,node43280x65514,by simp⟩

theorem node3477776x4192932 : directEndpoint [5,4,4,4,2,2,1] [3,3,2,2,2,1,1,1,1,1,1,1,1,1,1] = (108 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1],70),([5,4,3,2,2,2,1],0),([5,4,4,4,2],-38)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435344x524116,node436496x524116,node332048x524116,by simp⟩

theorem node53776x65514 : directEndpoint [5,5,3,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-416 : ℤ) := by
  decide +kernel

theorem node14472x16378 : directEndpoint [4,4,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (75 : ℤ) := by
  decide +kernel

theorem node14864x16378 : directEndpoint [5,5,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-105 : ℤ) := by
  decide +kernel

theorem node8720x16378 : directEndpoint [5,5,4] [2,2,1,1,1,1,1,1,1,1,1,1] = (198 : ℤ) := by
  decide +kernel

theorem node57872x65514 : directEndpoint [5,5,4,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-378 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],75),([5,5,2,1,1],-105),([5,5,4],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x16378,node14864x16378,node8720x16378,by simp⟩

theorem node401936x524116 : directEndpoint [5,5,4,4,1] [3,2,2,2,1,1,1,1,1,1,1,1,1,1] = (38 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,1],-416),([5,5,4,1,1],-378)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node53776x65514,node57872x65514,by simp⟩

theorem node430144x524116 : directEndpoint [7,6,3,2,1] [3,2,2,2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,1],-416),([7,3,3,2,1],320),([7,6,1,1,1],-448),([7,6,3],1184)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node53776x65514,node53824x65514,node61504x65514,node36928x65514,by simp⟩

theorem node462912x524116 : directEndpoint [7,6,4,1,1] [3,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],-378),([7,6,1,1,1],-448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65514,node61504x65514,by simp⟩

theorem node3215424x4192932 : directEndpoint [7,6,4,4,1] [3,3,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-108 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,1],38),([7,6,3,2,1],0),([7,6,4,1,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node401936x524116,node430144x524116,node462912x524116,by simp⟩

theorem node55644224x67086920 : directEndpoint [7,6,4,4,2,2,1] [4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-216 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2,2,1],108),([7,6,4,4,1],-108)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3477776x4192932,node3215424x4192932,by simp⟩

theorem pass67086920 : sourceCheck [4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67086920]
  decide +kernel

theorem node10532x16298 : directEndpoint [3,3,3,3,2] [2,2,2,2,1,1,1,1,1,1] = (6 : ℤ) := by
  decide +kernel

theorem node10896x16298 : directEndpoint [5,3,2,2,2] [2,2,2,2,1,1,1,1,1,1] = (19 : ℤ) := by
  decide +kernel

theorem node9360x16298 : directEndpoint [5,3,3,3] [2,2,2,2,1,1,1,1,1,1] = (-17 : ℤ) := by
  decide +kernel

theorem node42128x65194 : directEndpoint [5,3,3,3,2] [2,2,2,2,2,1,1,1,1,1,1] = (-30 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],6),([5,3,2,2,2],19),([5,3,3,3],-17)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x16298,node10896x16298,node9360x16298,by simp⟩

theorem node435344x521556 : directEndpoint [5,3,3,3,2,2,1] [3,2,2,2,2,2,1,1,1,1,1,1] = (190 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],160),([5,3,3,3,2],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x65194,node42128x65194,by simp⟩

theorem node43280x65194 : directEndpoint [5,4,3,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (80 : ℤ) := by
  decide +kernel

theorem node436496x521556 : directEndpoint [5,4,3,2,2,2,1] [3,2,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,2,1],-80),([5,2,2,2,2,2,1],160),([5,4,3,1,1,1,1],160),([5,4,3,2,2],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54564x65194,node54608x65194,node63760x65194,node43280x65194,by simp⟩

theorem node332048x521556 : directEndpoint [5,4,4,4,2] [3,2,2,2,2,2,1,1,1,1,1,1] = (-110 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-30),([5,4,3,2,2],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65194,node43280x65194,by simp⟩

theorem node3477776x4172452 : directEndpoint [5,4,4,4,2,2,1] [3,3,2,2,2,2,2,1,1,1,1,1,1] = (300 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1],190),([5,4,3,2,2,2,1],0),([5,4,4,4,2],-110)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435344x521556,node436496x521556,node332048x521556,by simp⟩

theorem node53776x65194 : directEndpoint [5,5,3,2,1] [2,2,2,2,2,1,1,1,1,1,1] = (-80 : ℤ) := by
  decide +kernel

theorem node14472x16298 : directEndpoint [4,4,4,1,1] [2,2,2,2,1,1,1,1,1,1] = (-17 : ℤ) := by
  decide +kernel

theorem node14864x16298 : directEndpoint [5,5,2,1,1] [2,2,2,2,1,1,1,1,1,1] = (19 : ℤ) := by
  decide +kernel

theorem node8720x16298 : directEndpoint [5,5,4] [2,2,2,2,1,1,1,1,1,1] = (6 : ℤ) := by
  decide +kernel

theorem node57872x65194 : directEndpoint [5,5,4,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],-17),([5,5,2,1,1],19),([5,5,4],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x16298,node14864x16298,node8720x16298,by simp⟩

theorem node401936x521556 : directEndpoint [5,5,4,4,1] [3,2,2,2,2,2,1,1,1,1,1,1] = (110 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,1],-80),([5,5,4,1,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node53776x65194,node57872x65194,by simp⟩

theorem node430144x521556 : directEndpoint [7,6,3,2,1] [3,2,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,1],-80),([7,3,3,2,1],-160),([7,6,1,1,1],-160),([7,6,3],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node53776x65194,node53824x65194,node61504x65194,node36928x65194,by simp⟩

theorem node462912x521556 : directEndpoint [7,6,4,1,1] [3,2,2,2,2,2,1,1,1,1,1,1] = (-190 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],30),([7,6,1,1,1],-160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65194,node61504x65194,by simp⟩

theorem node3215424x4172452 : directEndpoint [7,6,4,4,1] [3,3,2,2,2,2,2,1,1,1,1,1,1] = (-300 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,1],110),([7,6,3,2,1],0),([7,6,4,1,1],-190)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node401936x521556,node430144x521556,node462912x521556,by simp⟩

theorem node55644224x66759240 : directEndpoint [7,6,4,4,2,2,1] [4,3,3,2,2,2,2,2,1,1,1,1,1,1] = (-600 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2,2,1],300),([7,6,4,4,1],-300)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3477776x4172452,node3215424x4172452,by simp⟩

theorem pass66759240 : sourceCheck [4,3,3,2,2,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x66759240]
  decide +kernel

#print axioms pass66759240
end
end KiwiLean.S0047.FiniteAtlas26
