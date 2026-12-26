import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas26Data
import KiwiLean.S0047.FiniteAtlas26Tree0

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas26
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node54608x65534 : directEndpoint [5,2,2,2,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-20384 : ℤ) := by
  decide +kernel

theorem node62736x65534 : directEndpoint [5,4,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-64064 : ℤ) := by
  decide +kernel

theorem node218384x262138 : directEndpoint [5,4,2,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (43680 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],-20384),([5,4,2,2,1,1,1],-64064)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x65534,node62736x65534,by simp⟩

theorem node63760x65534 : directEndpoint [5,4,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-43680 : ℤ) := by
  decide +kernel

theorem node51472x65534 : directEndpoint [5,4,3,3,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-4576 : ℤ) := by
  decide +kernel

theorem node248080x262138 : directEndpoint [5,4,3,3,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (24960 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,1,1,1],-64064),([5,4,3,1,1,1,1],-43680),([5,4,3,3,1],-4576)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62736x65534,node63760x65534,node51472x65534,by simp⟩

theorem node870672x1048554 : directEndpoint [5,4,3,3,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-68640 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1],43680),([5,4,3,3,1,1,1],24960)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218384x262138,node248080x262138,by simp⟩

theorem node54564x65534 : directEndpoint [3,3,3,2,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-20592 : ℤ) := by
  decide +kernel

theorem node62608x65534 : directEndpoint [5,3,3,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-73008 : ℤ) := by
  decide +kernel

theorem node218256x262138 : directEndpoint [5,3,3,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (72800 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,2,1],-20592),([5,2,2,2,2,2,1],-20384),([5,3,3,2,1,1,1],-73008)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54564x65534,node54608x65534,node62608x65534,by simp⟩

theorem node53520x65534 : directEndpoint [5,4,4,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (4576 : ℤ) := by
  decide +kernel

theorem node250128x262138 : directEndpoint [5,4,4,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (4368 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,1,1,1],-73008),([5,4,2,2,1,1,1],-64064),([5,4,4,2,1],4576)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62608x65534,node62736x65534,node53520x65534,by simp⟩

theorem node872720x1048554 : directEndpoint [5,4,4,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-33488 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,2,1],72800),([5,4,2,2,2,2,1],43680),([5,4,4,2,1,1,1],4368)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218256x262138,node218384x262138,node250128x262138,by simp⟩

theorem node200976x262138 : directEndpoint [5,4,4,4,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (9152 : ℤ) := by
  decide +kernel

theorem node987408x1048554 : directEndpoint [5,4,4,4,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-29744 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,1,1,1],24960),([5,4,4,2,1,1,1],4368),([5,4,4,4,1],9152)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node248080x262138,node250128x262138,node200976x262138,by simp⟩

theorem node3477776x4194218 : directEndpoint [5,4,4,4,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (64896 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2,2,1],-68640),([5,4,4,2,2,2,1],-33488),([5,4,4,4,1,1,1],-29744)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node870672x1048554,node872720x1048554,node987408x1048554,by simp⟩

theorem node62784x65534 : directEndpoint [7,2,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-4928 : ℤ) := by
  decide +kernel

theorem node218432x262138 : directEndpoint [7,2,2,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-15456 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],-20384),([7,2,2,2,1,1,1],-4928)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x65534,node62784x65534,by simp⟩

theorem node64576x65534 : directEndpoint [7,4,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (4928 : ℤ) := by
  decide +kernel

theorem node54336x65534 : directEndpoint [7,4,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (64064 : ℤ) := by
  decide +kernel

theorem node250944x262138 : directEndpoint [7,4,2,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-137984 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,1,1,1],-64064),([7,2,2,2,1,1,1],-4928),([7,4,1,1,1,1,1],4928),([7,4,2,2,1],64064)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62736x65534,node62784x65534,node64576x65534,node54336x65534,by simp⟩

theorem node873536x1048554 : directEndpoint [7,4,2,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (166208 : ℤ) := by
  refine certified_endpoint [([5,4,2,2,2,2,1],43680),([7,2,2,2,2,2,1],-15456),([7,4,2,2,1,1,1],-137984)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218384x262138,node218432x262138,node250944x262138,by simp⟩

theorem node58432x65534 : directEndpoint [7,4,3,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (73008 : ℤ) := by
  decide +kernel

theorem node255040x262138 : directEndpoint [7,4,3,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-111760 : ℤ) := by
  refine certified_endpoint [([5,4,3,1,1,1,1],-43680),([7,4,1,1,1,1,1],4928),([7,4,3,1,1],73008)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node63760x65534,node64576x65534,node58432x65534,by simp⟩

theorem node205888x262138 : directEndpoint [7,4,3,3,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (4368 : ℤ) := by
  decide +kernel

theorem node992320x1048554 : directEndpoint [7,4,3,3,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (46816 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,1,1,1],24960),([7,4,2,2,1,1,1],-137984),([7,4,3,1,1,1,1],-111760),([7,4,3,3,1],4368)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node248080x262138,node250944x262138,node255040x262138,node205888x262138,by simp⟩

theorem node3482688x4194218 : directEndpoint [7,4,3,3,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-281664 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2,2,1],-68640),([7,4,2,2,2,2,1],166208),([7,4,3,3,1,1,1],46816)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node870672x1048554,node873536x1048554,node992320x1048554,by simp⟩

theorem node53824x65534 : directEndpoint [7,3,3,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (43680 : ℤ) := by
  decide +kernel

theorem node250432x262138 : directEndpoint [7,3,3,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-111760 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,1,1,1],-73008),([7,2,2,2,1,1,1],-4928),([7,3,3,2,1],43680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node62608x65534,node62784x65534,node53824x65534,by simp⟩

theorem node873024x1048554 : directEndpoint [7,3,3,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (200016 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,2,1],72800),([7,2,2,2,2,2,1],-15456),([7,3,3,2,1,1,1],-111760)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218256x262138,node218432x262138,node250432x262138,by simp⟩

theorem node214080x262138 : directEndpoint [7,4,4,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (24960 : ℤ) := by
  decide +kernel

theorem node1000512x1048554 : directEndpoint [7,4,4,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-46816 : ℤ) := by
  refine certified_endpoint [([5,4,4,2,1,1,1],4368),([7,3,3,2,1,1,1],-111760),([7,4,2,2,1,1,1],-137984),([7,4,4,2,1],24960)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node250128x262138,node250432x262138,node250944x262138,node214080x262138,by simp⟩

theorem node3490880x4194218 : directEndpoint [7,4,4,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-20480 : ℤ) := by
  refine certified_endpoint [([5,4,4,2,2,2,1],-33488),([7,3,3,2,2,2,1],200016),([7,4,2,2,2,2,1],166208),([7,4,4,2,1,1,1],-46816)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872720x1048554,node873024x1048554,node873536x1048554,node1000512x1048554,by simp⟩

theorem node803904x1048554 : directEndpoint [7,4,4,4,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (29744 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,1],9152),([7,4,3,3,1],4368),([7,4,4,2,1],24960)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node200976x262138,node205888x262138,node214080x262138,by simp⟩

theorem node3949632x4194218 : directEndpoint [7,4,4,4,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-153120 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,1,1,1],-29744),([7,4,3,3,1,1,1],46816),([7,4,4,2,1,1,1],-46816),([7,4,4,4,1],29744)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node987408x1048554,node992320x1048554,node1000512x1048554,node803904x1048554,by simp⟩

theorem node13911104x16776874 : directEndpoint [7,4,4,4,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (479200 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2,2,1],64896),([7,4,3,3,2,2,1],-281664),([7,4,4,2,2,2,1],-20480),([7,4,4,4,1,1,1],-153120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3477776x4194218,node3482688x4194218,node3490880x4194218,node3949632x4194218,by simp⟩

theorem node258112x262138 : directEndpoint [7,6,1,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-15456 : ℤ) := by
  decide +kernel

theorem node217152x262138 : directEndpoint [7,6,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (43680 : ℤ) := by
  decide +kernel

theorem node1003584x1048554 : directEndpoint [7,6,2,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-166208 : ℤ) := by
  refine certified_endpoint [([7,4,2,2,1,1,1],-137984),([7,6,1,1,1,1,1],-15456),([7,6,2,2,1],43680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node250944x262138,node258112x262138,node217152x262138,by simp⟩

theorem node3493952x4194218 : directEndpoint [7,6,2,2,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (332416 : ℤ) := by
  refine certified_endpoint [([7,4,2,2,2,2,1],166208),([7,6,2,2,1,1,1],-166208)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node873536x1048554,node1003584x1048554,by simp⟩

theorem node233536x262138 : directEndpoint [7,6,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (72800 : ℤ) := by
  decide +kernel

theorem node1019968x1048554 : directEndpoint [7,6,3,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-200016 : ℤ) := by
  refine certified_endpoint [([7,4,3,1,1,1,1],-111760),([7,6,1,1,1,1,1],-15456),([7,6,3,1,1],72800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node255040x262138,node258112x262138,node233536x262138,by simp⟩

theorem node823360x1048554 : directEndpoint [7,6,3,3,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (33488 : ℤ) := by
  refine certified_endpoint [([7,4,3,3,1],4368),([7,6,2,2,1],43680),([7,6,3,1,1],72800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node205888x262138,node217152x262138,node233536x262138,by simp⟩

theorem node3969088x4194218 : directEndpoint [7,6,3,3,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-20480 : ℤ) := by
  refine certified_endpoint [([7,4,3,3,1,1,1],46816),([7,6,2,2,1,1,1],-166208),([7,6,3,1,1,1,1],-200016),([7,6,3,3,1],33488)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node992320x1048554,node1003584x1048554,node1019968x1048554,node823360x1048554,by simp⟩

theorem node13930560x16776874 : directEndpoint [7,6,3,3,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-593600 : ℤ) := by
  refine certified_endpoint [([7,4,3,3,2,2,1],-281664),([7,6,2,2,2,2,1],332416),([7,6,3,3,1,1,1],-20480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3482688x4194218,node3493952x4194218,node3969088x4194218,by simp⟩

theorem node856128x1048554 : directEndpoint [7,6,4,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (68640 : ℤ) := by
  refine certified_endpoint [([7,4,4,2,1],24960),([7,6,2,2,1],43680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node214080x262138,node217152x262138,by simp⟩

theorem node4001856x4194218 : directEndpoint [7,6,4,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-281664 : ℤ) := by
  refine certified_endpoint [([7,4,4,2,1,1,1],-46816),([7,6,2,2,1,1,1],-166208),([7,6,4,2,1],68640)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1000512x1048554,node1003584x1048554,node856128x1048554,by simp⟩

theorem node13963328x16776874 : directEndpoint [7,6,4,2,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (593600 : ℤ) := by
  refine certified_endpoint [([7,4,4,2,2,2,1],-20480),([7,6,2,2,2,2,1],332416),([7,6,4,2,1,1,1],-281664)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3490880x4194218,node3493952x4194218,node4001856x4194218,by simp⟩

theorem node3215424x4194218 : directEndpoint [7,6,4,4,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (64896 : ℤ) := by
  refine certified_endpoint [([7,4,4,4,1],29744),([7,6,3,3,1],33488),([7,6,4,2,1],68640)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node803904x1048554,node823360x1048554,node856128x1048554,by simp⟩

theorem node15798336x16776874 : directEndpoint [7,6,4,4,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-479200 : ℤ) := by
  refine certified_endpoint [([7,4,4,4,1,1,1],-153120),([7,6,3,3,1,1,1],-20480),([7,6,4,2,1,1,1],-281664),([7,6,4,4,1],64896)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3949632x4194218,node3969088x4194218,node4001856x4194218,node3215424x4194218,by simp⟩

theorem node55644224x67107498 : directEndpoint [7,6,4,4,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (2145600 : ℤ) := by
  refine certified_endpoint [([7,4,4,4,2,2,1],479200),([7,6,3,3,2,2,1],-593600),([7,6,4,2,2,2,1],593600),([7,6,4,4,1,1,1],-479200)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13911104x16776874,node13930560x16776874,node13963328x16776874,node15798336x16776874,by simp⟩

theorem pass67107498 : sourceCheck [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67107498]
  decide +kernel

#print axioms pass67107498
end
end KiwiLean.S0047.FiniteAtlas26
