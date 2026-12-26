import KiwiLean.S0047.FiniteEndpointChildren
import KiwiLean.S0047.FiniteAtlas26Data
import KiwiLean.S0047.FiniteAtlas26Tree11

/-! Shared character subproblems for the high-branching source classes. -/
namespace KiwiLean.S0047.FiniteAtlas26
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem node13652x15018 : directEndpoint [3,2,2,2,2,2,1] [2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node3924x3754 : directEndpoint [3,2,2,2,1,1,1] [2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node4048x3754 : directEndpoint [5,2,1,1,1,1,1] [2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node3408x3754 : directEndpoint [5,2,2,2,1] [2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node15696x15018 : directEndpoint [5,2,2,2,1,1,1] [2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,1,1,1],0),([5,2,1,1,1,1,1],0),([5,2,2,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3924x3754,node4048x3754,node3408x3754,by simp⟩

theorem node54608x60074 : directEndpoint [5,2,2,2,2,2,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1],0),([5,2,2,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13652x15018,node15696x15018,by simp⟩

theorem node10532x15018 : directEndpoint [3,3,3,3,2] [2,2,2,2,2,2,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem node10896x15018 : directEndpoint [5,3,2,2,2] [2,2,2,2,2,2,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node9360x15018 : directEndpoint [5,3,3,3] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem node42128x60074 : directEndpoint [5,3,3,3,2] [2,2,2,2,2,2,2,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([3,3,3,3,2],-10),([5,3,2,2,2],15),([5,3,3,3],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node10532x15018,node10896x15018,node9360x15018,by simp⟩

theorem node435344x480596 : directEndpoint [5,3,3,3,2,2,1] [3,2,2,2,2,2,2,2,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],0),([5,3,3,3,2],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x60074,node42128x60074,by simp⟩

theorem node15652x15018 : directEndpoint [3,3,3,2,1,1,1] [2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node54564x60074 : directEndpoint [3,3,3,2,2,2,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2,1],0),([3,3,3,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node13652x15018,node15652x15018,by simp⟩

theorem node16144x15018 : directEndpoint [5,4,1,1,1,1,1] [2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node14608x15018 : directEndpoint [5,4,3,1,1] [2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node63760x60074 : directEndpoint [5,4,3,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,4,1,1,1,1,1],0),([5,4,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node16144x15018,node14608x15018,by simp⟩

theorem node43280x60074 : directEndpoint [5,4,3,2,2] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node436496x480596 : directEndpoint [5,4,3,2,2,2,1] [3,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,2,1],0),([5,2,2,2,2,2,1],0),([5,4,3,1,1,1,1],0),([5,4,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54564x60074,node54608x60074,node63760x60074,node43280x60074,by simp⟩

theorem node332048x480596 : directEndpoint [5,4,4,4,2] [3,2,2,2,2,2,2,2,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],-70),([5,4,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x60074,node43280x60074,by simp⟩

theorem node3477776x3844772 : directEndpoint [5,4,4,4,2,2,1] [3,3,2,2,2,2,2,2,2,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1],70),([5,4,3,2,2,2,1],0),([5,4,4,4,2],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435344x480596,node436496x480596,node332048x480596,by simp⟩

theorem node53776x60074 : directEndpoint [5,5,3,2,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node14472x15018 : directEndpoint [4,4,4,1,1] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem node14864x15018 : directEndpoint [5,5,2,1,1] [2,2,2,2,2,2,1,1] = (15 : ℤ) := by
  decide +kernel

theorem node8720x15018 : directEndpoint [5,5,4] [2,2,2,2,2,2,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem node57872x60074 : directEndpoint [5,5,4,1,1] [2,2,2,2,2,2,2,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([4,4,4,1,1],-45),([5,5,2,1,1],15),([5,5,4],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node14472x15018,node14864x15018,node8720x15018,by simp⟩

theorem node401936x480596 : directEndpoint [5,5,4,4,1] [3,2,2,2,2,2,2,2,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,1],0),([5,5,4,1,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node53776x60074,node57872x60074,by simp⟩

theorem node53824x60074 : directEndpoint [7,3,3,2,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node61504x60074 : directEndpoint [7,6,1,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node36928x60074 : directEndpoint [7,6,3] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node430144x480596 : directEndpoint [7,6,3,2,1] [3,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,1],0),([7,3,3,2,1],0),([7,6,1,1,1],0),([7,6,3],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node53776x60074,node53824x60074,node61504x60074,node36928x60074,by simp⟩

theorem node462912x480596 : directEndpoint [7,6,4,1,1] [3,2,2,2,2,2,2,2,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],70),([7,6,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x60074,node61504x60074,by simp⟩

theorem node3215424x3844772 : directEndpoint [7,6,4,4,1] [3,3,2,2,2,2,2,2,2,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,1],70),([7,6,3,2,1],0),([7,6,4,1,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node401936x480596,node430144x480596,node462912x480596,by simp⟩

theorem node55644224x61516360 : directEndpoint [7,6,4,4,2,2,1] [4,3,3,2,2,2,2,2,2,2,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2,2,1],140),([7,6,4,4,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3477776x3844772,node3215424x3844772,by simp⟩

theorem pass61516360 : sourceCheck [4,3,3,2,2,2,2,2,2,2,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x61516360]
  decide +kernel

theorem node54608x65364 : directEndpoint [5,2,2,2,2,2,1] [3,2,2,2,1,1,1,1,1,1,1] = (28 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1],-29),([5,2,2,1,1,1,1],120),([5,2,2,2,2],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6826x8170,node8016x8170,node5456x8170,by simp⟩

theorem node42128x65364 : directEndpoint [5,3,3,3,2] [3,2,2,2,1,1,1,1,1,1,1] = (63 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],63),([5,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x8170,node7312x8170,by simp⟩

theorem node435344x522916 : directEndpoint [5,3,3,3,2,2,1] [3,3,2,2,2,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],28),([5,3,3,3,2],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x65364,node42128x65364,by simp⟩

theorem node54564x65364 : directEndpoint [3,3,3,2,2,2,1] [3,2,2,2,1,1,1,1,1,1,1] = (-50 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1],-29),([3,3,3,1,1,1,1],-45),([3,3,3,2,2],-24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6826x8170,node7972x8170,node5412x8170,by simp⟩

theorem node6416x8170 : directEndpoint [5,4,3,1] [2,2,2,1,1,1,1,1,1,1] = (7 : ℤ) := by
  decide +kernel

theorem node63760x65364 : directEndpoint [5,4,3,1,1,1,1] [3,2,2,2,1,1,1,1,1,1,1] = (-68 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],-45),([5,2,2,1,1,1,1],120),([5,4,3,1],7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x8170,node8016x8170,node6416x8170,by simp⟩

theorem node43280x65364 : directEndpoint [5,4,3,2,2] [3,2,2,2,1,1,1,1,1,1,1] = (-46 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],-24),([5,2,2,2,2],63),([5,4,3,1],7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x8170,node5456x8170,node6416x8170,by simp⟩

theorem node436496x522916 : directEndpoint [5,4,3,2,2,2,1] [3,3,2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,2,1],-50),([5,2,2,2,2,2,1],28),([5,4,3,1,1,1,1],-68),([5,4,3,2,2],-46)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54564x65364,node54608x65364,node63760x65364,node43280x65364,by simp⟩

theorem node332048x522916 : directEndpoint [5,4,4,4,2] [3,3,2,2,2,1,1,1,1,1,1,1] = (109 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],63),([5,4,3,2,2],-46)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x65364,node43280x65364,by simp⟩

theorem node3477776x4183332 : directEndpoint [5,4,4,4,2,2,1] [3,3,3,2,2,2,1,1,1,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1],-35),([5,4,3,2,2,2,1],0),([5,4,4,4,2],109)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435344x522916,node436496x522916,node332048x522916,by simp⟩

theorem node53776x65364 : directEndpoint [5,5,3,2,1] [3,2,2,2,1,1,1,1,1,1,1] = (46 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,1],-7),([5,5,1,1,1],-63),([5,5,3],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6728x8170,node7696x8170,node4624x8170,by simp⟩

theorem node57872x65364 : directEndpoint [5,5,4,1,1] [3,2,2,2,1,1,1,1,1,1,1] = (-63 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],0),([5,5,1,1,1],-63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x8170,node7696x8170,by simp⟩

theorem node401936x522916 : directEndpoint [5,5,4,4,1] [3,3,2,2,2,1,1,1,1,1,1,1] = (-109 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,1],46),([5,5,4,1,1],-63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node53776x65364,node57872x65364,by simp⟩

theorem node53824x65364 : directEndpoint [7,3,3,2,1] [3,2,2,2,1,1,1,1,1,1,1] = (68 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,1],-7),([7,3,1,1,1],-120),([7,3,3],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6728x8170,node7744x8170,node4672x8170,by simp⟩

theorem node4160x8170 : directEndpoint [7,6] [2,2,2,1,1,1,1,1,1,1] = (29 : ℤ) := by
  decide +kernel

theorem node61504x65364 : directEndpoint [7,6,1,1,1] [3,2,2,2,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1],-63),([7,3,1,1,1],-120),([7,6],29)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7696x8170,node7744x8170,node4160x8170,by simp⟩

theorem node36928x65364 : directEndpoint [7,6,3] [3,2,2,2,1,1,1,1,1,1,1] = (50 : ℤ) := by
  decide +kernel

theorem node430144x522916 : directEndpoint [7,6,3,2,1] [3,3,2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,1],46),([7,3,3,2,1],68),([7,6,1,1,1],-28),([7,6,3],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node53776x65364,node53824x65364,node61504x65364,node36928x65364,by simp⟩

theorem node462912x522916 : directEndpoint [7,6,4,1,1] [3,3,2,2,2,1,1,1,1,1,1,1] = (35 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],-63),([7,6,1,1,1],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x65364,node61504x65364,by simp⟩

theorem node3215424x4183332 : directEndpoint [7,6,4,4,1] [3,3,3,2,2,2,1,1,1,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,1],-109),([7,6,3,2,1],0),([7,6,4,1,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node401936x522916,node430144x522916,node462912x522916,by simp⟩

theorem node55644224x66933320 : directEndpoint [7,6,4,4,2,2,1] [4,3,3,3,2,2,2,1,1,1,1,1,1,1] = (288 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2,2,1],-144),([7,6,4,4,1],144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3477776x4183332,node3215424x4183332,by simp⟩

theorem pass66933320 : sourceCheck [4,3,3,3,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x66933320]
  decide +kernel

theorem node54608x62804 : directEndpoint [5,2,2,2,2,2,1] [3,2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1],-5),([5,2,2,1,1,1,1],0),([5,2,2,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6826x7850,node8016x7850,node5456x7850,by simp⟩

theorem node42128x62804 : directEndpoint [5,3,3,3,2] [3,2,2,2,2,2,1,1,1] = (15 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],15),([5,3,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5456x7850,node7312x7850,by simp⟩

theorem node435344x502436 : directEndpoint [5,3,3,3,2,2,1] [3,3,2,2,2,2,2,1,1,1] = (-35 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2,1],-20),([5,3,3,3,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54608x62804,node42128x62804,by simp⟩

theorem node54564x62804 : directEndpoint [3,3,3,2,2,2,1] [3,2,2,2,2,2,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([2,2,2,2,2,2,1],-5),([3,3,3,1,1,1,1],15),([3,3,3,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6826x7850,node7972x7850,node5412x7850,by simp⟩

theorem node6416x7850 : directEndpoint [5,4,3,1] [2,2,2,2,2,1,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem node63760x62804 : directEndpoint [5,4,3,1,1,1,1] [3,2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([3,3,3,1,1,1,1],15),([5,2,2,1,1,1,1],0),([5,4,3,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7972x7850,node8016x7850,node6416x7850,by simp⟩

theorem node43280x62804 : directEndpoint [5,4,3,2,2] [3,2,2,2,2,2,1,1,1] = (-10 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2],0),([5,2,2,2,2],15),([5,4,3,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node5412x7850,node5456x7850,node6416x7850,by simp⟩

theorem node436496x502436 : directEndpoint [5,4,3,2,2,2,1] [3,3,2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([3,3,3,2,2,2,1],10),([5,2,2,2,2,2,1],-20),([5,4,3,1,1,1,1],-20),([5,4,3,2,2],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node54564x62804,node54608x62804,node63760x62804,node43280x62804,by simp⟩

theorem node332048x502436 : directEndpoint [5,4,4,4,2] [3,3,2,2,2,2,2,1,1,1] = (25 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2],15),([5,4,3,2,2],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node42128x62804,node43280x62804,by simp⟩

theorem node3477776x4019492 : directEndpoint [5,4,4,4,2,2,1] [3,3,3,2,2,2,2,2,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,2,2,1],-35),([5,4,3,2,2,2,1],0),([5,4,4,4,2],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node435344x502436,node436496x502436,node332048x502436,by simp⟩

theorem node53776x62804 : directEndpoint [5,5,3,2,1] [3,2,2,2,2,2,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,1],5),([5,5,1,1,1],-15),([5,5,3],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6728x7850,node7696x7850,node4624x7850,by simp⟩

theorem node57872x62804 : directEndpoint [5,5,4,1,1] [3,2,2,2,2,2,1,1,1] = (-15 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1],0),([5,5,1,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7312x7850,node7696x7850,by simp⟩

theorem node401936x502436 : directEndpoint [5,5,4,4,1] [3,3,2,2,2,2,2,1,1,1] = (-25 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,1],10),([5,5,4,1,1],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node53776x62804,node57872x62804,by simp⟩

theorem node53824x62804 : directEndpoint [7,3,3,2,1] [3,2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([4,3,3,2,1],5),([7,3,1,1,1],0),([7,3,3],-15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node6728x7850,node7744x7850,node4672x7850,by simp⟩

theorem node4160x7850 : directEndpoint [7,6] [2,2,2,2,2,1,1,1] = (5 : ℤ) := by
  decide +kernel

theorem node61504x62804 : directEndpoint [7,6,1,1,1] [3,2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([5,5,1,1,1],-15),([7,3,1,1,1],0),([7,6],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node7696x7850,node7744x7850,node4160x7850,by simp⟩

theorem node36928x62804 : directEndpoint [7,6,3] [3,2,2,2,2,2,1,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem node430144x502436 : directEndpoint [7,6,3,2,1] [3,3,2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([5,5,3,2,1],10),([7,3,3,2,1],20),([7,6,1,1,1],20),([7,6,3],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node53776x62804,node53824x62804,node61504x62804,node36928x62804,by simp⟩

theorem node462912x502436 : directEndpoint [7,6,4,1,1] [3,3,2,2,2,2,2,1,1,1] = (35 : ℤ) := by
  refine certified_endpoint [([5,5,4,1,1],-15),([7,6,1,1,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node57872x62804,node61504x62804,by simp⟩

theorem node3215424x4019492 : directEndpoint [7,6,4,4,1] [3,3,3,2,2,2,2,2,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([5,5,4,4,1],-25),([7,6,3,2,1],0),([7,6,4,1,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node401936x502436,node430144x502436,node462912x502436,by simp⟩

theorem node55644224x64311880 : directEndpoint [7,6,4,4,2,2,1] [4,3,3,3,2,2,2,2,2,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2,2,1],-60),([7,6,4,4,1],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3477776x4019492,node3215424x4019492,by simp⟩

theorem pass64311880 : sourceCheck [4,3,3,3,2,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x64311880]
  decide +kernel

theorem node218256x261460 : directEndpoint [5,3,3,2,2,2,1] [3,2,2,2,2,1,1,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],-102),([5,3,3,2,2],-42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x32682,node21648x32682,by simp⟩

theorem node26896x32682 : directEndpoint [5,4,3,2,1] [2,2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node200976x261460 : directEndpoint [5,4,4,4,1] [3,2,2,2,2,1,1,1,1,1,1,1] = (-216 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],-108),([5,4,3,2,1],0),([5,4,4,1,1],-108)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x32682,node26896x32682,node28944x32682,by simp⟩

theorem node3477776x4183368 : directEndpoint [5,4,4,4,2,2,1] [4,3,2,2,2,2,1,1,1,1,1,1,1] = (-276 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,2,1],-60),([5,4,4,4,1],-216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218256x261460,node200976x261460,by simp⟩

theorem node233536x261460 : directEndpoint [7,6,3,1,1] [3,2,2,2,2,1,1,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1],-42),([7,3,3,1,1],-102)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29200x32682,node29248x32682,by simp⟩

theorem node3215424x4183368 : directEndpoint [7,6,4,4,1] [4,3,2,2,2,2,1,1,1,1,1,1,1] = (276 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,1],-216),([7,6,3,1,1],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node200976x261460,node233536x261460,by simp⟩

theorem node55644224x66933896 : directEndpoint [7,6,4,4,2,2,1] [4,4,3,2,2,2,2,1,1,1,1,1,1,1] = (552 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2,2,1],-276),([7,6,4,4,1],276)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3477776x4183368,node3215424x4183368,by simp⟩

theorem pass66933896 : sourceCheck [4,4,3,2,2,2,2,1,1,1,1,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x66933896]
  decide +kernel

theorem node218256x251220 : directEndpoint [5,3,3,2,2,2,1] [3,2,2,2,2,2,2,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([5,3,3,1,1,1,1],30),([5,3,3,2,2],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node31888x31402,node21648x31402,by simp⟩

theorem node26896x31402 : directEndpoint [5,4,3,2,1] [2,2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem node200976x251220 : directEndpoint [5,4,4,4,1] [3,2,2,2,2,2,2,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([5,3,3,3,1],-20),([5,4,3,2,1],0),([5,4,4,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node25744x31402,node26896x31402,node28944x31402,by simp⟩

theorem node3477776x4019528 : directEndpoint [5,4,4,4,2,2,1] [4,3,2,2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  refine certified_endpoint [([5,3,3,2,2,2,1],60),([5,4,4,4,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node218256x251220,node200976x251220,by simp⟩

theorem node233536x251220 : directEndpoint [7,6,3,1,1] [3,2,2,2,2,2,2,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([5,5,3,1,1],-30),([7,3,3,1,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node29200x31402,node29248x31402,by simp⟩

theorem node3215424x4019528 : directEndpoint [7,6,4,4,1] [4,3,2,2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,1],-40),([7,6,3,1,1],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node200976x251220,node233536x251220,by simp⟩

theorem node55644224x64312456 : directEndpoint [7,6,4,4,2,2,1] [4,4,3,2,2,2,2,2,2,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([5,4,4,4,2,2,1],20),([7,6,4,4,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨node3477776x4019528,node3215424x4019528,by simp⟩

theorem pass64312456 : sourceCheck [4,4,3,2,2,2,2,2,2,1,1,1] = true := by
  simp only [sourceCheck,sourceHint,source,node55644224x64312456]
  decide +kernel

#print axioms pass64312456
end
end KiwiLean.S0047.FiniteAtlas26
