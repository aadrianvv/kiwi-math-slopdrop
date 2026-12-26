import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas26Data
import KiwiLean.S0047.FiniteAtlas26Tree2

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas26
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node13652x16298 : directEndpoint [3,2,2,2,2,2,1] [2,2,2,2,1,1,1,1,1,1] = (32 : ℤ) := by
  decide +kernel

theorem node3924x4074 : directEndpoint [3,2,2,2,1,1,1] [2,2,2,1,1,1,1,1,1] = (-32 : ℤ) := by
  decide +kernel

theorem node4048x4074 : directEndpoint [5,2,1,1,1,1,1] [2,2,2,1,1,1,1,1,1] = (48 : ℤ) := by
  decide +kernel

theorem node3408x4074 : directEndpoint [5,2,2,2,1] [2,2,2,1,1,1,1,1,1] = (48 : ℤ) := by
  decide +kernel

theorem node15696x16298 : directEndpoint [5,2,2,2,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (-128 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,1,1,1],-32),([5,2,1,1,1,1,1],48),([5,2,2,2,1],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3924x4074,node4048x4074,node3408x4074,by simp⟩

theorem node54608x65194 : directEndpoint [5,2,2,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1] = (160 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1],32),([5,2,2,2,1,1,1],-128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13652x16298,node15696x16298,by simp⟩

theorem node16144x16298 : directEndpoint [5,4,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (96 : ℤ) := by
  decide +kernel

theorem node13584x16298 : directEndpoint [5,4,2,2,1] [2,2,2,2,1,1,1,1,1,1] = (96 : ℤ) := by
  decide +kernel

theorem node62736x65194 : directEndpoint [5,4,2,2,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-320 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,1,1,1],-128),([5,4,1,1,1,1,1],96),([5,4,2,2,1],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15696x16298,node16144x16298,node13584x16298,by simp⟩

theorem node218384x260778 : directEndpoint [5,4,2,2,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (480 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],160),([5,4,2,2,1,1,1],-320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x65194,node62736x65194,by simp⟩

theorem node14608x16298 : directEndpoint [5,4,3,1,1] [2,2,2,2,1,1,1,1,1,1] = (-64 : ℤ) := by
  decide +kernel

theorem node63760x65194 : directEndpoint [5,4,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (160 : ℤ) := by
  refine certified_endpoint [([5,4,1,1,1,1,1],96),([5,4,3,1,1],-64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16144x16298,node14608x16298,by simp⟩

theorem node51472x65194 : directEndpoint [5,4,3,3,1] [2,2,2,2,2,1,1,1,1,1,1] = (-160 : ℤ) := by
  decide +kernel

theorem node248080x260778 : directEndpoint [5,4,3,3,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (640 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,1,1,1],-320),([5,4,3,1,1,1,1],160),([5,4,3,3,1],-160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62736x65194,node63760x65194,node51472x65194,by simp⟩

theorem node870672x1043114 : directEndpoint [5,4,3,3,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1120 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1],480),([5,4,3,3,1,1,1],640)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218384x260778,node248080x260778,by simp⟩

theorem node15652x16298 : directEndpoint [3,3,3,2,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (48 : ℤ) := by
  decide +kernel

theorem node54564x65194 : directEndpoint [3,3,3,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1] = (-80 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1],32),([3,3,3,2,1,1,1],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13652x16298,node15652x16298,by simp⟩

theorem node13456x16298 : directEndpoint [5,3,3,2,1] [2,2,2,2,1,1,1,1,1,1] = (-64 : ℤ) := by
  decide +kernel

theorem node62608x65194 : directEndpoint [5,3,3,2,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (240 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,1,1,1],48),([5,2,2,2,1,1,1],-128),([5,3,3,2,1],-64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15652x16298,node15696x16298,node13456x16298,by simp⟩

theorem node218256x260778 : directEndpoint [5,3,3,2,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-480 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,2,1],-80),([5,2,2,2,2,2,1],160),([5,3,3,2,1,1,1],240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54564x65194,node54608x65194,node62608x65194,by simp⟩

theorem node53520x65194 : directEndpoint [5,4,4,2,1] [2,2,2,2,2,1,1,1,1,1,1] = (160 : ℤ) := by
  decide +kernel

theorem node250128x260778 : directEndpoint [5,4,4,2,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-720 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,1,1,1],240),([5,4,2,2,1,1,1],-320),([5,4,4,2,1],160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62608x65194,node62736x65194,node53520x65194,by simp⟩

theorem node872720x1043114 : directEndpoint [5,4,4,2,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (1680 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,2,1],-480),([5,4,2,2,2,2,1],480),([5,4,4,2,1,1,1],-720)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218256x260778,node218384x260778,node250128x260778,by simp⟩

theorem node200976x260778 : directEndpoint [5,4,4,4,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (320 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,1],-160),([5,4,4,2,1],160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51472x65194,node53520x65194,by simp⟩

theorem node987408x1043114 : directEndpoint [5,4,4,4,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1680 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,1,1,1],640),([5,4,4,2,1,1,1],-720),([5,4,4,4,1],320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node248080x260778,node250128x260778,node200976x260778,by simp⟩

theorem node3477776x4172458 : directEndpoint [5,4,4,4,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (4480 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2,2,1],-1120),([5,4,4,2,2,2,1],1680),([5,4,4,4,1,1,1],-1680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node870672x1043114,node872720x1043114,node987408x1043114,by simp⟩

theorem node16192x16298 : directEndpoint [7,2,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (96 : ℤ) := by
  decide +kernel

theorem node13632x16298 : directEndpoint [7,2,2,2,1] [2,2,2,2,1,1,1,1,1,1] = (96 : ℤ) := by
  decide +kernel

theorem node62784x65194 : directEndpoint [7,2,2,2,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-320 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,1,1,1],-128),([7,2,1,1,1,1,1],96),([7,2,2,2,1],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15696x16298,node16192x16298,node13632x16298,by simp⟩

theorem node218432x260778 : directEndpoint [7,2,2,2,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (480 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],160),([7,2,2,2,1,1,1],-320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x65194,node62784x65194,by simp⟩

theorem node15424x16298 : directEndpoint [7,4,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (-128 : ℤ) := by
  decide +kernel

theorem node64576x65194 : directEndpoint [7,4,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (320 : ℤ) := by
  refine certified_endpoint [([5,4,1,1,1,1,1],96),([7,2,1,1,1,1,1],96),([7,4,1,1,1],-128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16144x16298,node16192x16298,node15424x16298,by simp⟩

theorem node54336x65194 : directEndpoint [7,4,2,2,1] [2,2,2,2,2,1,1,1,1,1,1] = (320 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,1],96),([7,2,2,2,1],96),([7,4,1,1,1],-128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13584x16298,node13632x16298,node15424x16298,by simp⟩

theorem node250944x260778 : directEndpoint [7,4,2,2,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-1280 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,1,1,1],-320),([7,2,2,2,1,1,1],-320),([7,4,1,1,1,1,1],320),([7,4,2,2,1],320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62736x65194,node62784x65194,node64576x65194,node54336x65194,by simp⟩

theorem node873536x1043114 : directEndpoint [7,4,2,2,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (2240 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1],480),([7,2,2,2,2,2,1],480),([7,4,2,2,1,1,1],-1280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218384x260778,node218432x260778,node250944x260778,by simp⟩

theorem node9280x16298 : directEndpoint [7,4,3] [2,2,2,2,1,1,1,1,1,1] = (48 : ℤ) := by
  decide +kernel

theorem node58432x65194 : directEndpoint [7,4,3,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([5,4,3,1,1],-64),([7,4,1,1,1],-128),([7,4,3],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14608x16298,node15424x16298,node9280x16298,by simp⟩

theorem node255040x260778 : directEndpoint [7,4,3,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (720 : ℤ) := by
  refine certified_endpoint [([5,4,3,1,1,1,1],160),([7,4,1,1,1,1,1],320),([7,4,3,1,1],-240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63760x65194,node64576x65194,node58432x65194,by simp⟩

theorem node205888x260778 : directEndpoint [7,4,3,3,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-720 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,1],-160),([7,4,2,2,1],320),([7,4,3,1,1],-240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51472x65194,node54336x65194,node58432x65194,by simp⟩

theorem node992320x1043114 : directEndpoint [7,4,3,3,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (3360 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,1,1,1],640),([7,4,2,2,1,1,1],-1280),([7,4,3,1,1,1,1],720),([7,4,3,3,1],-720)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node248080x260778,node250944x260778,node255040x260778,node205888x260778,by simp⟩

theorem node3482688x4172458 : directEndpoint [7,4,3,3,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-6720 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2,2,1],-1120),([7,4,2,2,2,2,1],2240),([7,4,3,3,1,1,1],3360)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node870672x1043114,node873536x1043114,node992320x1043114,by simp⟩

theorem node53824x65194 : directEndpoint [7,3,3,2,1] [2,2,2,2,2,1,1,1,1,1,1] = (-160 : ℤ) := by
  decide +kernel

theorem node250432x260778 : directEndpoint [7,3,3,2,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (720 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,1,1,1],240),([7,2,2,2,1,1,1],-320),([7,3,3,2,1],-160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62608x65194,node62784x65194,node53824x65194,by simp⟩

theorem node873024x1043114 : directEndpoint [7,3,3,2,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1680 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,2,1],-480),([7,2,2,2,2,2,1],480),([7,3,3,2,1,1,1],720)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218256x260778,node218432x260778,node250432x260778,by simp⟩

theorem node214080x260778 : directEndpoint [7,4,4,2,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (640 : ℤ) := by
  refine certified_endpoint [([5,4,4,2,1],160),([7,3,3,2,1],-160),([7,4,2,2,1],320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node53520x65194,node53824x65194,node54336x65194,by simp⟩

theorem node1000512x1043114 : directEndpoint [7,4,4,2,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-3360 : ℤ) := by
  refine certified_endpoint [([5,4,4,2,1,1,1],-720),([7,3,3,2,1,1,1],720),([7,4,2,2,1,1,1],-1280),([7,4,4,2,1],640)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node250128x260778,node250432x260778,node250944x260778,node214080x260778,by simp⟩

theorem node3490880x4172458 : directEndpoint [7,4,4,2,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (8960 : ℤ) := by
  refine certified_endpoint [([5,4,4,2,2,2,1],1680),([7,3,3,2,2,2,1],-1680),([7,4,2,2,2,2,1],2240),([7,4,4,2,1,1,1],-3360)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872720x1043114,node873024x1043114,node873536x1043114,node1000512x1043114,by simp⟩

theorem node803904x1043114 : directEndpoint [7,4,4,4,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (1680 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,1],320),([7,4,3,3,1],-720),([7,4,4,2,1],640)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node200976x260778,node205888x260778,node214080x260778,by simp⟩

theorem node3949632x4172458 : directEndpoint [7,4,4,4,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-10080 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,1,1,1],-1680),([7,4,3,3,1,1,1],3360),([7,4,4,2,1,1,1],-3360),([7,4,4,4,1],1680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node987408x1043114,node992320x1043114,node1000512x1043114,node803904x1043114,by simp⟩

theorem node13911104x16689834 : directEndpoint [7,4,4,4,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (30240 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2,2,1],4480),([7,4,3,3,2,2,1],-6720),([7,4,4,2,2,2,1],8960),([7,4,4,4,1,1,1],-10080)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3477776x4172458,node3482688x4172458,node3490880x4172458,node3949632x4172458,by simp⟩

theorem node61504x65194 : directEndpoint [7,6,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-160 : ℤ) := by
  decide +kernel

theorem node258112x260778 : directEndpoint [7,6,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (480 : ℤ) := by
  refine certified_endpoint [([7,4,1,1,1,1,1],320),([7,6,1,1,1],-160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64576x65194,node61504x65194,by simp⟩

theorem node217152x260778 : directEndpoint [7,6,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (480 : ℤ) := by
  refine certified_endpoint [([7,4,2,2,1],320),([7,6,1,1,1],-160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54336x65194,node61504x65194,by simp⟩

theorem node1003584x1043114 : directEndpoint [7,6,2,2,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-2240 : ℤ) := by
  refine certified_endpoint [([7,4,2,2,1,1,1],-1280),([7,6,1,1,1,1,1],480),([7,6,2,2,1],480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node250944x260778,node258112x260778,node217152x260778,by simp⟩

theorem node3493952x4172458 : directEndpoint [7,6,2,2,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (4480 : ℤ) := by
  refine certified_endpoint [([7,4,2,2,2,2,1],2240),([7,6,2,2,1,1,1],-2240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node873536x1043114,node1003584x1043114,by simp⟩

theorem node36928x65194 : directEndpoint [7,6,3] [2,2,2,2,2,1,1,1,1,1,1] = (80 : ℤ) := by
  decide +kernel

theorem node233536x260778 : directEndpoint [7,6,3,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-480 : ℤ) := by
  refine certified_endpoint [([7,4,3,1,1],-240),([7,6,1,1,1],-160),([7,6,3],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node58432x65194,node61504x65194,node36928x65194,by simp⟩

theorem node1019968x1043114 : directEndpoint [7,6,3,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (1680 : ℤ) := by
  refine certified_endpoint [([7,4,3,1,1,1,1],720),([7,6,1,1,1,1,1],480),([7,6,3,1,1],-480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node255040x260778,node258112x260778,node233536x260778,by simp⟩

theorem node823360x1043114 : directEndpoint [7,6,3,3,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1680 : ℤ) := by
  refine certified_endpoint [([7,4,3,3,1],-720),([7,6,2,2,1],480),([7,6,3,1,1],-480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205888x260778,node217152x260778,node233536x260778,by simp⟩

theorem node3969088x4172458 : directEndpoint [7,6,3,3,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (8960 : ℤ) := by
  refine certified_endpoint [([7,4,3,3,1,1,1],3360),([7,6,2,2,1,1,1],-2240),([7,6,3,1,1,1,1],1680),([7,6,3,3,1],-1680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node992320x1043114,node1003584x1043114,node1019968x1043114,node823360x1043114,by simp⟩

theorem node13930560x16689834 : directEndpoint [7,6,3,3,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-20160 : ℤ) := by
  refine certified_endpoint [([7,4,3,3,2,2,1],-6720),([7,6,2,2,2,2,1],4480),([7,6,3,3,1,1,1],8960)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3482688x4172458,node3493952x4172458,node3969088x4172458,by simp⟩

theorem node856128x1043114 : directEndpoint [7,6,4,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (1120 : ℤ) := by
  refine certified_endpoint [([7,4,4,2,1],640),([7,6,2,2,1],480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node214080x260778,node217152x260778,by simp⟩

theorem node4001856x4172458 : directEndpoint [7,6,4,2,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-6720 : ℤ) := by
  refine certified_endpoint [([7,4,4,2,1,1,1],-3360),([7,6,2,2,1,1,1],-2240),([7,6,4,2,1],1120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1000512x1043114,node1003584x1043114,node856128x1043114,by simp⟩

theorem node13963328x16689834 : directEndpoint [7,6,4,2,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (20160 : ℤ) := by
  refine certified_endpoint [([7,4,4,2,2,2,1],8960),([7,6,2,2,2,2,1],4480),([7,6,4,2,1,1,1],-6720)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3490880x4172458,node3493952x4172458,node4001856x4172458,by simp⟩

theorem node3215424x4172458 : directEndpoint [7,6,4,4,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (4480 : ℤ) := by
  refine certified_endpoint [([7,4,4,4,1],1680),([7,6,3,3,1],-1680),([7,6,4,2,1],1120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node803904x1043114,node823360x1043114,node856128x1043114,by simp⟩

theorem node15798336x16689834 : directEndpoint [7,6,4,4,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-30240 : ℤ) := by
  refine certified_endpoint [([7,4,4,4,1,1,1],-10080),([7,6,3,3,1,1,1],8960),([7,6,4,2,1,1,1],-6720),([7,6,4,4,1],4480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3949632x4172458,node3969088x4172458,node4001856x4172458,node3215424x4172458,by simp⟩

theorem node55644224x66759338 : directEndpoint [7,6,4,4,2,2,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (100800 : ℤ) := by
  refine certified_endpoint [([7,4,4,4,2,2,1],30240),([7,6,3,3,2,2,1],-20160),([7,6,4,2,2,2,1],20160),([7,6,4,4,1,1,1],-30240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13911104x16689834,node13930560x16689834,node13963328x16689834,node15798336x16689834,by simp⟩

theorem pass66759338 : sourceCheck [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x66759338]
  decide +kernel

#print axioms pass66759338
end
end KiwiLean.S0047.FiniteAtlas26
