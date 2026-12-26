import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas26Data
import KiwiLean.S0047.FiniteAtlas26Tree1

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas26
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node13652x16378 : directEndpoint [3,2,2,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (448 : ℤ) := by
  decide +kernel

theorem node3924x4094 : directEndpoint [3,2,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-448 : ℤ) := by
  decide +kernel

theorem node4048x4094 : directEndpoint [5,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-288 : ℤ) := by
  decide +kernel

theorem node3408x4094 : directEndpoint [5,2,2,2,1] [2,1,1,1,1,1,1,1,1,1,1] = (-160 : ℤ) := by
  decide +kernel

theorem node15696x16378 : directEndpoint [5,2,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,1,1,1],-448),([5,2,1,1,1,1,1],-288),([5,2,2,2,1],-160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3924x4094,node4048x4094,node3408x4094,by simp⟩

theorem node54608x65514 : directEndpoint [5,2,2,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (448 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1],448),([5,2,2,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13652x16378,node15696x16378,by simp⟩

theorem node16144x16378 : directEndpoint [5,4,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-448 : ℤ) := by
  decide +kernel

theorem node13584x16378 : directEndpoint [5,4,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-320 : ℤ) := by
  decide +kernel

theorem node62736x65514 : directEndpoint [5,4,2,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (768 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,1,1,1],0),([5,4,1,1,1,1,1],-448),([5,4,2,2,1],-320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15696x16378,node16144x16378,node13584x16378,by simp⟩

theorem node218384x262058 : directEndpoint [5,4,2,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-320 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],448),([5,4,2,2,1,1,1],768)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x65514,node62736x65514,by simp⟩

theorem node14608x16378 : directEndpoint [5,4,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-128 : ℤ) := by
  decide +kernel

theorem node63760x65514 : directEndpoint [5,4,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-320 : ℤ) := by
  refine certified_endpoint [([5,4,1,1,1,1,1],-448),([5,4,3,1,1],-128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16144x16378,node14608x16378,by simp⟩

theorem node51472x65514 : directEndpoint [5,4,3,3,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (192 : ℤ) := by
  decide +kernel

theorem node248080x262058 : directEndpoint [5,4,3,3,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1280 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,1,1,1],768),([5,4,3,1,1,1,1],-320),([5,4,3,3,1],192)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62736x65514,node63760x65514,node51472x65514,by simp⟩

theorem node870672x1048234 : directEndpoint [5,4,3,3,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1600 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1],-320),([5,4,3,3,1,1,1],-1280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218384x262058,node248080x262058,by simp⟩

theorem node15652x16378 : directEndpoint [3,3,3,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (736 : ℤ) := by
  decide +kernel

theorem node54564x65514 : directEndpoint [3,3,3,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1184 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1],448),([3,3,3,2,1,1,1],736)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13652x16378,node15652x16378,by simp⟩

theorem node13456x16378 : directEndpoint [5,3,3,2,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-128 : ℤ) := by
  decide +kernel

theorem node62608x65514 : directEndpoint [5,3,3,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (864 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,1,1,1],736),([5,2,2,2,1,1,1],0),([5,3,3,2,1],-128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15652x16378,node15696x16378,node13456x16378,by simp⟩

theorem node218256x262058 : directEndpoint [5,3,3,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-2496 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,2,1],-1184),([5,2,2,2,2,2,1],448),([5,3,3,2,1,1,1],864)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54564x65514,node54608x65514,node62608x65514,by simp⟩

theorem node53520x65514 : directEndpoint [5,4,4,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-192 : ℤ) := by
  decide +kernel

theorem node250128x262058 : directEndpoint [5,4,4,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (96 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,1,1,1],864),([5,4,2,2,1,1,1],768),([5,4,4,2,1],-192)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62608x65514,node62736x65514,node53520x65514,by simp⟩

theorem node872720x1048234 : directEndpoint [5,4,4,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2080 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,2,1],-2496),([5,4,2,2,2,2,1],-320),([5,4,4,2,1,1,1],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218256x262058,node218384x262058,node250128x262058,by simp⟩

theorem node200976x262058 : directEndpoint [5,4,4,4,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-384 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,1],192),([5,4,4,2,1],-192)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51472x65514,node53520x65514,by simp⟩

theorem node987408x1048234 : directEndpoint [5,4,4,4,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1760 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,1,1,1],-1280),([5,4,4,2,1,1,1],96),([5,4,4,4,1],-384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node248080x262058,node250128x262058,node200976x262058,by simp⟩

theorem node3477776x4192938 : directEndpoint [5,4,4,4,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1280 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2,2,1],1600),([5,4,4,2,2,2,1],2080),([5,4,4,4,1,1,1],1760)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node870672x1048234,node872720x1048234,node987408x1048234,by simp⟩

theorem node16192x16378 : directEndpoint [7,2,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-576 : ℤ) := by
  decide +kernel

theorem node13632x16378 : directEndpoint [7,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-448 : ℤ) := by
  decide +kernel

theorem node62784x65514 : directEndpoint [7,2,2,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (1024 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,1,1,1],0),([7,2,1,1,1,1,1],-576),([7,2,2,2,1],-448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node15696x16378,node16192x16378,node13632x16378,by simp⟩

theorem node218432x262058 : directEndpoint [7,2,2,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-576 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],448),([7,2,2,2,1,1,1],1024)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x65514,node62784x65514,by simp⟩

theorem node15424x16378 : directEndpoint [7,4,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node64576x65514 : directEndpoint [7,4,1,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1024 : ℤ) := by
  refine certified_endpoint [([5,4,1,1,1,1,1],-448),([7,2,1,1,1,1,1],-576),([7,4,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16144x16378,node16192x16378,node15424x16378,by simp⟩

theorem node54336x65514 : directEndpoint [7,4,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-768 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,1],-320),([7,2,2,2,1],-448),([7,4,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13584x16378,node13632x16378,node15424x16378,by simp⟩

theorem node250944x262058 : directEndpoint [7,4,2,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (3584 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,1,1,1],768),([7,2,2,2,1,1,1],1024),([7,4,1,1,1,1,1],-1024),([7,4,2,2,1],-768)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62736x65514,node62784x65514,node64576x65514,node54336x65514,by simp⟩

theorem node873536x1048234 : directEndpoint [7,4,2,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-4480 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1],-320),([7,2,2,2,2,2,1],-576),([7,4,2,2,1,1,1],3584)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218384x262058,node218432x262058,node250944x262058,by simp⟩

theorem node9280x16378 : directEndpoint [7,4,3] [2,2,1,1,1,1,1,1,1,1,1,1] = (736 : ℤ) := by
  decide +kernel

theorem node58432x65514 : directEndpoint [7,4,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-864 : ℤ) := by
  refine certified_endpoint [([5,4,3,1,1],-128),([7,4,1,1,1],0),([7,4,3],736)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14608x16378,node15424x16378,node9280x16378,by simp⟩

theorem node255040x262058 : directEndpoint [7,4,3,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-480 : ℤ) := by
  refine certified_endpoint [([5,4,3,1,1,1,1],-320),([7,4,1,1,1,1,1],-1024),([7,4,3,1,1],-864)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63760x65514,node64576x65514,node58432x65514,by simp⟩

theorem node205888x262058 : directEndpoint [7,4,3,3,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (96 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,1],192),([7,4,2,2,1],-768),([7,4,3,1,1],-864)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node51472x65514,node54336x65514,node58432x65514,by simp⟩

theorem node992320x1048234 : directEndpoint [7,4,3,3,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-5440 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,1,1,1],-1280),([7,4,2,2,1,1,1],3584),([7,4,3,1,1,1,1],-480),([7,4,3,3,1],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node248080x262058,node250944x262058,node255040x262058,node205888x262058,by simp⟩

theorem node3482688x4192938 : directEndpoint [7,4,3,3,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (11520 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2,2,1],1600),([7,4,2,2,2,2,1],-4480),([7,4,3,3,1,1,1],-5440)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node870672x1048234,node873536x1048234,node992320x1048234,by simp⟩

theorem node53824x65514 : directEndpoint [7,3,3,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (320 : ℤ) := by
  decide +kernel

theorem node250432x262058 : directEndpoint [7,3,3,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-480 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,1,1,1],864),([7,2,2,2,1,1,1],1024),([7,3,3,2,1],320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62608x65514,node62784x65514,node53824x65514,by simp⟩

theorem node873024x1048234 : directEndpoint [7,3,3,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1440 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,2,1],-2496),([7,2,2,2,2,2,1],-576),([7,3,3,2,1,1,1],-480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218256x262058,node218432x262058,node250432x262058,by simp⟩

theorem node214080x262058 : directEndpoint [7,4,4,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1280 : ℤ) := by
  refine certified_endpoint [([5,4,4,2,1],-192),([7,3,3,2,1],320),([7,4,2,2,1],-768)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node53520x65514,node53824x65514,node54336x65514,by simp⟩

theorem node1000512x1048234 : directEndpoint [7,4,4,2,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (5440 : ℤ) := by
  refine certified_endpoint [([5,4,4,2,1,1,1],96),([7,3,3,2,1,1,1],-480),([7,4,2,2,1,1,1],3584),([7,4,4,2,1],-1280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node250128x262058,node250432x262058,node250944x262058,node214080x262058,by simp⟩

theorem node3490880x4192938 : directEndpoint [7,4,4,2,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-6400 : ℤ) := by
  refine certified_endpoint [([5,4,4,2,2,2,1],2080),([7,3,3,2,2,2,1],-1440),([7,4,2,2,2,2,1],-4480),([7,4,4,2,1,1,1],5440)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872720x1048234,node873024x1048234,node873536x1048234,node1000512x1048234,by simp⟩

theorem node803904x1048234 : directEndpoint [7,4,4,4,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1760 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,1],-384),([7,4,3,3,1],96),([7,4,4,2,1],-1280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node200976x262058,node205888x262058,node214080x262058,by simp⟩

theorem node3949632x4192938 : directEndpoint [7,4,4,4,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (14400 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,1,1,1],1760),([7,4,3,3,1,1,1],-5440),([7,4,4,2,1,1,1],5440),([7,4,4,4,1],-1760)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node987408x1048234,node992320x1048234,node1000512x1048234,node803904x1048234,by simp⟩

theorem node13911104x16771754 : directEndpoint [7,4,4,4,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-33600 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2,2,1],-1280),([7,4,3,3,2,2,1],11520),([7,4,4,2,2,2,1],-6400),([7,4,4,4,1,1,1],14400)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3477776x4192938,node3482688x4192938,node3490880x4192938,node3949632x4192938,by simp⟩

theorem node61504x65514 : directEndpoint [7,6,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-448 : ℤ) := by
  decide +kernel

theorem node258112x262058 : directEndpoint [7,6,1,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-576 : ℤ) := by
  refine certified_endpoint [([7,4,1,1,1,1,1],-1024),([7,6,1,1,1],-448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node64576x65514,node61504x65514,by simp⟩

theorem node217152x262058 : directEndpoint [7,6,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-320 : ℤ) := by
  refine certified_endpoint [([7,4,2,2,1],-768),([7,6,1,1,1],-448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54336x65514,node61504x65514,by simp⟩

theorem node1003584x1048234 : directEndpoint [7,6,2,2,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (4480 : ℤ) := by
  refine certified_endpoint [([7,4,2,2,1,1,1],3584),([7,6,1,1,1,1,1],-576),([7,6,2,2,1],-320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node250944x262058,node258112x262058,node217152x262058,by simp⟩

theorem node3493952x4192938 : directEndpoint [7,6,2,2,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-8960 : ℤ) := by
  refine certified_endpoint [([7,4,2,2,2,2,1],-4480),([7,6,2,2,1,1,1],4480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node873536x1048234,node1003584x1048234,by simp⟩

theorem node36928x65514 : directEndpoint [7,6,3] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (1184 : ℤ) := by
  decide +kernel

theorem node233536x262058 : directEndpoint [7,6,3,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-2496 : ℤ) := by
  refine certified_endpoint [([7,4,3,1,1],-864),([7,6,1,1,1],-448),([7,6,3],1184)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node58432x65514,node61504x65514,node36928x65514,by simp⟩

theorem node1019968x1048234 : directEndpoint [7,6,3,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1440 : ℤ) := by
  refine certified_endpoint [([7,4,3,1,1,1,1],-480),([7,6,1,1,1,1,1],-576),([7,6,3,1,1],-2496)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node255040x262058,node258112x262058,node233536x262058,by simp⟩

theorem node823360x1048234 : directEndpoint [7,6,3,3,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-2080 : ℤ) := by
  refine certified_endpoint [([7,4,3,3,1],96),([7,6,2,2,1],-320),([7,6,3,1,1],-2496)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205888x262058,node217152x262058,node233536x262058,by simp⟩

theorem node3969088x4192938 : directEndpoint [7,6,3,3,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-6400 : ℤ) := by
  refine certified_endpoint [([7,4,3,3,1,1,1],-5440),([7,6,2,2,1,1,1],4480),([7,6,3,1,1,1,1],1440),([7,6,3,3,1],-2080)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node992320x1048234,node1003584x1048234,node1019968x1048234,node823360x1048234,by simp⟩

theorem node13930560x16771754 : directEndpoint [7,6,3,3,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (26880 : ℤ) := by
  refine certified_endpoint [([7,4,3,3,2,2,1],11520),([7,6,2,2,2,2,1],-8960),([7,6,3,3,1,1,1],-6400)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3482688x4192938,node3493952x4192938,node3969088x4192938,by simp⟩

theorem node856128x1048234 : directEndpoint [7,6,4,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1600 : ℤ) := by
  refine certified_endpoint [([7,4,4,2,1],-1280),([7,6,2,2,1],-320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node214080x262058,node217152x262058,by simp⟩

theorem node4001856x4192938 : directEndpoint [7,6,4,2,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (11520 : ℤ) := by
  refine certified_endpoint [([7,4,4,2,1,1,1],5440),([7,6,2,2,1,1,1],4480),([7,6,4,2,1],-1600)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1000512x1048234,node1003584x1048234,node856128x1048234,by simp⟩

theorem node13963328x16771754 : directEndpoint [7,6,4,2,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-26880 : ℤ) := by
  refine certified_endpoint [([7,4,4,2,2,2,1],-6400),([7,6,2,2,2,2,1],-8960),([7,6,4,2,1,1,1],11520)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3490880x4192938,node3493952x4192938,node4001856x4192938,by simp⟩

theorem node3215424x4192938 : directEndpoint [7,6,4,4,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1280 : ℤ) := by
  refine certified_endpoint [([7,4,4,4,1],-1760),([7,6,3,3,1],-2080),([7,6,4,2,1],-1600)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node803904x1048234,node823360x1048234,node856128x1048234,by simp⟩

theorem node15798336x16771754 : directEndpoint [7,6,4,4,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (33600 : ℤ) := by
  refine certified_endpoint [([7,4,4,4,1,1,1],14400),([7,6,3,3,1,1,1],-6400),([7,6,4,2,1,1,1],11520),([7,6,4,4,1],-1280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3949632x4192938,node3969088x4192938,node4001856x4192938,node3215424x4192938,by simp⟩

theorem node55644224x67087018 : directEndpoint [7,6,4,4,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-120960 : ℤ) := by
  refine certified_endpoint [([7,4,4,4,2,2,1],-33600),([7,6,3,3,2,2,1],26880),([7,6,4,2,2,2,1],-26880),([7,6,4,4,1,1,1],33600)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13911104x16771754,node13930560x16771754,node13963328x16771754,node15798336x16771754,by simp⟩

theorem pass67087018 : sourceCheck [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67087018]
  decide +kernel

#print axioms pass67087018
end
end KiwiLean.S0047.FiniteAtlas26
