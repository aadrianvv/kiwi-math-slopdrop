import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas26Data

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas26
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node870672x1048574 : directEndpoint [5,4,3,3,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-13436800 : ℤ) := by
  decide +kernel

theorem node872720x1048574 : directEndpoint [5,4,4,2,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-8415680 : ℤ) := by
  decide +kernel

theorem node987408x1048574 : directEndpoint [5,4,4,4,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-2333760 : ℤ) := by
  decide +kernel

theorem node3477776x4194298 : directEndpoint [5,4,4,4,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (7354880 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2,2,1],-13436800),([5,4,4,2,2,2,1],-8415680),([5,4,4,4,1,1,1],-2333760)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node870672x1048574,node872720x1048574,node987408x1048574,by simp⟩

theorem node873536x1048574 : directEndpoint [7,4,2,2,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-3198720 : ℤ) := by
  decide +kernel

theorem node992320x1048574 : directEndpoint [7,4,3,3,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-837760 : ℤ) := by
  decide +kernel

theorem node3482688x4194298 : directEndpoint [7,4,3,3,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-9400320 : ℤ) := by
  refine certified_endpoint [([5,4,3,3,2,2,1],-13436800),([7,4,2,2,2,2,1],-3198720),([7,4,3,3,1,1,1],-837760)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node870672x1048574,node873536x1048574,node992320x1048574,by simp⟩

theorem node873024x1048574 : directEndpoint [7,3,3,2,2,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-3965760 : ℤ) := by
  decide +kernel

theorem node1000512x1048574 : directEndpoint [7,4,4,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (837760 : ℤ) := by
  decide +kernel

theorem node3490880x4194298 : directEndpoint [7,4,4,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-8486400 : ℤ) := by
  refine certified_endpoint [([5,4,4,2,2,2,1],-8415680),([7,3,3,2,2,2,1],-3965760),([7,4,2,2,2,2,1],-3198720),([7,4,4,2,1,1,1],837760)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node872720x1048574,node873024x1048574,node873536x1048574,node1000512x1048574,by simp⟩

theorem node803904x1048574 : directEndpoint [7,4,4,4,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (2333760 : ℤ) := by
  decide +kernel

theorem node3949632x4194298 : directEndpoint [7,4,4,4,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-2992000 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,1,1,1],-2333760),([7,4,3,3,1,1,1],-837760),([7,4,4,2,1,1,1],837760),([7,4,4,4,1],2333760)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node987408x1048574,node992320x1048574,node1000512x1048574,node803904x1048574,by simp⟩

theorem node13911104x16777194 : directEndpoint [7,4,4,4,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (11260800 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2,2,1],7354880),([7,4,3,3,2,2,1],-9400320),([7,4,4,2,2,2,1],-8486400),([7,4,4,4,1,1,1],-2992000)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3477776x4194298,node3482688x4194298,node3490880x4194298,node3949632x4194298,by simp⟩

theorem node1003584x1048574 : directEndpoint [7,6,2,2,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (3198720 : ℤ) := by
  decide +kernel

theorem node3493952x4194298 : directEndpoint [7,6,2,2,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-6397440 : ℤ) := by
  refine certified_endpoint [([7,4,2,2,2,2,1],-3198720),([7,6,2,2,1,1,1],3198720)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node873536x1048574,node1003584x1048574,by simp⟩

theorem node1019968x1048574 : directEndpoint [7,6,3,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (3965760 : ℤ) := by
  decide +kernel

theorem node823360x1048574 : directEndpoint [7,6,3,3,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (8415680 : ℤ) := by
  decide +kernel

theorem node3969088x4194298 : directEndpoint [7,6,3,3,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-8486400 : ℤ) := by
  refine certified_endpoint [([7,4,3,3,1,1,1],-837760),([7,6,2,2,1,1,1],3198720),([7,6,3,1,1,1,1],3965760),([7,6,3,3,1],8415680)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node992320x1048574,node1003584x1048574,node1019968x1048574,node823360x1048574,by simp⟩

theorem node13930560x16777194 : directEndpoint [7,6,3,3,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (5483520 : ℤ) := by
  refine certified_endpoint [([7,4,3,3,2,2,1],-9400320),([7,6,2,2,2,2,1],-6397440),([7,6,3,3,1,1,1],-8486400)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3482688x4194298,node3493952x4194298,node3969088x4194298,by simp⟩

theorem node856128x1048574 : directEndpoint [7,6,4,2,1] [2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (13436800 : ℤ) := by
  decide +kernel

theorem node4001856x4194298 : directEndpoint [7,6,4,2,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-9400320 : ℤ) := by
  refine certified_endpoint [([7,4,4,2,1,1,1],837760),([7,6,2,2,1,1,1],3198720),([7,6,4,2,1],13436800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node1000512x1048574,node1003584x1048574,node856128x1048574,by simp⟩

theorem node13963328x16777194 : directEndpoint [7,6,4,2,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-5483520 : ℤ) := by
  refine certified_endpoint [([7,4,4,2,2,2,1],-8486400),([7,6,2,2,2,2,1],-6397440),([7,6,4,2,1,1,1],-9400320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3490880x4194298,node3493952x4194298,node4001856x4194298,by simp⟩

theorem node3215424x4194298 : directEndpoint [7,6,4,4,1] [2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (7354880 : ℤ) := by
  decide +kernel

theorem node15798336x16777194 : directEndpoint [7,6,4,4,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (-11260800 : ℤ) := by
  refine certified_endpoint [([7,4,4,4,1,1,1],-2992000),([7,6,3,3,1,1,1],-8486400),([7,6,4,2,1,1,1],-9400320),([7,6,4,4,1],7354880)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3949632x4194298,node3969088x4194298,node4001856x4194298,node3215424x4194298,by simp⟩

theorem node55644224x67108778 : directEndpoint [7,6,4,4,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = (11554560 : ℤ) := by
  refine certified_endpoint [([7,4,4,4,2,2,1],11260800),([7,6,3,3,2,2,1],5483520),([7,6,4,2,2,2,1],-5483520),([7,6,4,4,1,1,1],-11260800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13911104x16777194,node13930560x16777194,node13963328x16777194,node15798336x16777194,by simp⟩

theorem pass67108778 : sourceCheck [2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x67108778]
  decide +kernel

#print axioms pass67108778
end
end KiwiLean.S0047.FiniteAtlas26
