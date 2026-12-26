import KiwiLean.S0047.FiniteAtlas26Tree15
import KiwiLean.S0047.FiniteEndpointFacts
import KiwiLean.S0047.FiniteAtlas26Data
namespace KiwiLean.S0047.FiniteAtlas26
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


theorem fact6x15392x16042 : directEndpoint [6,5,1,1,1] [2,2,2,2,2,1,1,1,1] = (-19 : ℤ) := by
  decide +kernel

theorem fact6x15488x16042 : directEndpoint [8,3,1,1,1] [2,2,2,2,2,1,1,1,1] = (-25 : ℤ) := by
  decide +kernel

theorem fact6x12416x16042 : directEndpoint [8,5,1] [2,2,2,2,2,1,1,1,1] = (6 : ℤ) := by
  decide +kernel

theorem fact6x61568x64170 : directEndpoint [8,5,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (-50 : ℤ) := by
  refine certified_endpoint [([6,5,1,1,1],-19),([8,3,1,1,1],-25),([8,5,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15392x16042,fact6x15488x16042,fact6x12416x16042,by simp⟩

theorem fact6x15872x16042 : directEndpoint [10,1,1,1,1] [2,2,2,2,2,1,1,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem fact6x12800x16042 : directEndpoint [10,3,1] [2,2,2,2,2,1,1,1,1] = (2 : ℤ) := by
  decide +kernel

theorem fact6x61952x64170 : directEndpoint [10,3,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (-32 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1],-25),([10,1,1,1,1],-5),([10,3,1],2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15488x16042,fact6x15872x16042,fact6x12800x16042,by simp⟩

theorem fact6x49664x64170 : directEndpoint [10,5,1] [2,2,2,2,2,2,1,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem fact6x246272x256682 : directEndpoint [10,5,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([8,5,1,1,1],-50),([10,3,1,1,1],-32),([10,5,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61568x64170,fact6x61952x64170,fact6x49664x64170,by simp⟩

theorem fact6x63488x64170 : directEndpoint [12,1,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (-3 : ℤ) := by
  decide +kernel

theorem fact6x51200x64170 : directEndpoint [12,3,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x247808x256682 : directEndpoint [12,3,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-35 : ℤ) := by
  refine certified_endpoint [([10,3,1,1,1],-32),([12,1,1,1,1],-3),([12,3,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61952x64170,fact6x63488x64170,fact6x51200x64170,by simp⟩

theorem fact6x198656x256682 : directEndpoint [12,5,1] [2,2,2,2,2,2,2,1,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem fact6x985088x1026730 : directEndpoint [12,5,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-133 : ℤ) := by
  refine certified_endpoint [([10,5,1,1,1],-90),([12,3,1,1,1],-35),([12,5,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x246272x256682,fact6x247808x256682,fact6x198656x256682,by simp⟩

theorem fact6x253952x256682 : directEndpoint [14,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x204800x256682 : directEndpoint [14,3,1] [2,2,2,2,2,2,2,1,1,1,1] = (-3 : ℤ) := by
  decide +kernel

theorem fact6x991232x1026730 : directEndpoint [14,3,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-32 : ℤ) := by
  refine certified_endpoint [([12,3,1,1,1],-35),([14,1,1,1,1],0),([14,3,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x247808x256682,fact6x253952x256682,fact6x204800x256682,by simp⟩

theorem fact6x794624x1026730 : directEndpoint [14,5,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (5 : ℤ) := by
  refine certified_endpoint [([12,5,1],8),([14,3,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x198656x256682,fact6x204800x256682,by simp⟩

theorem fact6x3940352x4106922 : directEndpoint [14,5,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-170 : ℤ) := by
  refine certified_endpoint [([12,5,1,1,1],-133),([14,3,1,1,1],-32),([14,5,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x985088x1026730,fact6x991232x1026730,fact6x794624x1026730,by simp⟩

theorem fact6x1015808x1026730 : directEndpoint [16,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (4 : ℤ) := by
  decide +kernel

theorem fact6x819200x1026730 : directEndpoint [16,3,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-7 : ℤ) := by
  decide +kernel

theorem fact6x3964928x4106922 : directEndpoint [16,3,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-21 : ℤ) := by
  refine certified_endpoint [([14,3,1,1,1],-32),([16,1,1,1,1],4),([16,3,1],-7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x991232x1026730,fact6x1015808x1026730,fact6x819200x1026730,by simp⟩

theorem fact6x3178496x4106922 : directEndpoint [16,5,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-2 : ℤ) := by
  refine certified_endpoint [([14,5,1],5),([16,3,1],-7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x794624x1026730,fact6x819200x1026730,by simp⟩

theorem fact6x15761408x16427690 : directEndpoint [16,5,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-189 : ℤ) := by
  refine certified_endpoint [([14,5,1,1,1],-170),([16,3,1,1,1],-21),([16,5,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3940352x4106922,fact6x3964928x4106922,fact6x3178496x4106922,by simp⟩

theorem fact6x917504x1026730 : directEndpoint [18,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem fact6x4063232x4106922 : directEndpoint [18,1,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (9 : ℤ) := by
  refine certified_endpoint [([16,1,1,1,1],4),([18,1,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x1015808x1026730,fact6x917504x1026730,by simp⟩

theorem fact6x3276800x4106922 : directEndpoint [18,3,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-12 : ℤ) := by
  decide +kernel

theorem fact6x15859712x16427690 : directEndpoint [18,3,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([16,3,1,1,1],-21),([18,1,1,1,1],9),([18,3,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3964928x4106922,fact6x4063232x4106922,fact6x3276800x4106922,by simp⟩

theorem fact6x12713984x16427690 : directEndpoint [18,5,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-14 : ℤ) := by
  refine certified_endpoint [([16,5,1],-2),([18,3,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3178496x4106922,fact6x3276800x4106922,by simp⟩

theorem fact6x63045632x65710762 : directEndpoint [18,5,1,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-175 : ℤ) := by
  refine certified_endpoint [([16,5,1,1,1],-189),([18,3,1,1,1],0),([18,5,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15761408x16427690,fact6x15859712x16427690,fact6x12713984x16427690,by simp⟩

theorem fact6x15392x16298 : directEndpoint [6,5,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (-67 : ℤ) := by
  decide +kernel

theorem fact6x15488x16298 : directEndpoint [8,3,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (-97 : ℤ) := by
  decide +kernel

theorem fact6x12416x16298 : directEndpoint [8,5,1] [2,2,2,2,1,1,1,1,1,1] = (46 : ℤ) := by
  decide +kernel

theorem fact6x61568x65194 : directEndpoint [8,5,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([6,5,1,1,1],-67),([8,3,1,1,1],-97),([8,5,1],46)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15392x16298,fact6x15488x16298,fact6x12416x16298,by simp⟩

theorem fact6x15872x16298 : directEndpoint [10,1,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (-29 : ℤ) := by
  decide +kernel

theorem fact6x12800x16298 : directEndpoint [10,3,1] [2,2,2,2,1,1,1,1,1,1] = (34 : ℤ) := by
  decide +kernel

theorem fact6x61952x65194 : directEndpoint [10,3,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-160 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1],-97),([10,1,1,1,1],-29),([10,3,1],34)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15488x16298,fact6x15872x16298,fact6x12800x16298,by simp⟩

theorem fact6x49664x65194 : directEndpoint [10,5,1] [2,2,2,2,2,1,1,1,1,1,1] = (80 : ℤ) := by
  decide +kernel

theorem fact6x246272x260778 : directEndpoint [10,5,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-450 : ℤ) := by
  refine certified_endpoint [([8,5,1,1,1],-210),([10,3,1,1,1],-160),([10,5,1],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61568x65194,fact6x61952x65194,fact6x49664x65194,by simp⟩

theorem fact6x63488x65194 : directEndpoint [12,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem fact6x51200x65194 : directEndpoint [12,3,1] [2,2,2,2,2,1,1,1,1,1,1] = (40 : ℤ) := by
  decide +kernel

theorem fact6x247808x260778 : directEndpoint [12,3,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-235 : ℤ) := by
  refine certified_endpoint [([10,3,1,1,1],-160),([12,1,1,1,1],-35),([12,3,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61952x65194,fact6x63488x65194,fact6x51200x65194,by simp⟩

theorem fact6x198656x260778 : directEndpoint [12,5,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem fact6x985088x1043114 : directEndpoint [12,5,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-805 : ℤ) := by
  refine certified_endpoint [([10,5,1,1,1],-450),([12,3,1,1,1],-235),([12,5,1],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x246272x260778,fact6x247808x260778,fact6x198656x260778,by simp⟩

theorem fact6x253952x260778 : directEndpoint [14,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-40 : ℤ) := by
  decide +kernel

theorem fact6x204800x260778 : directEndpoint [14,3,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (45 : ℤ) := by
  decide +kernel

theorem fact6x991232x1043114 : directEndpoint [14,3,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-320 : ℤ) := by
  refine certified_endpoint [([12,3,1,1,1],-235),([14,1,1,1,1],-40),([14,3,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x247808x260778,fact6x253952x260778,fact6x204800x260778,by simp⟩

theorem fact6x794624x1043114 : directEndpoint [14,5,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (165 : ℤ) := by
  refine certified_endpoint [([12,5,1],120),([14,3,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x198656x260778,fact6x204800x260778,by simp⟩

theorem fact6x3940352x4172458 : directEndpoint [14,5,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1290 : ℤ) := by
  refine certified_endpoint [([12,5,1,1,1],-805),([14,3,1,1,1],-320),([14,5,1],165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x985088x1043114,fact6x991232x1043114,fact6x794624x1043114,by simp⟩

theorem fact6x1015808x1043114 : directEndpoint [16,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-44 : ℤ) := by
  decide +kernel

theorem fact6x819200x1043114 : directEndpoint [16,3,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (49 : ℤ) := by
  decide +kernel

theorem fact6x3964928x4172458 : directEndpoint [16,3,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-413 : ℤ) := by
  refine certified_endpoint [([14,3,1,1,1],-320),([16,1,1,1,1],-44),([16,3,1],49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x991232x1043114,fact6x1015808x1043114,fact6x819200x1043114,by simp⟩

theorem fact6x3178496x4172458 : directEndpoint [16,5,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (214 : ℤ) := by
  refine certified_endpoint [([14,5,1],165),([16,3,1],49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x794624x1043114,fact6x819200x1043114,by simp⟩

theorem fact6x15761408x16689834 : directEndpoint [16,5,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1917 : ℤ) := by
  refine certified_endpoint [([14,5,1,1,1],-1290),([16,3,1,1,1],-413),([16,5,1],214)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3940352x4172458,fact6x3964928x4172458,fact6x3178496x4172458,by simp⟩

theorem fact6x917504x1043114 : directEndpoint [18,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (3 : ℤ) := by
  decide +kernel

theorem fact6x4063232x4172458 : directEndpoint [18,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-47 : ℤ) := by
  refine certified_endpoint [([16,1,1,1,1],-44),([18,1,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x1015808x1043114,fact6x917504x1043114,by simp⟩

theorem fact6x3276800x4172458 : directEndpoint [18,3,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (52 : ℤ) := by
  decide +kernel

theorem fact6x15859712x16689834 : directEndpoint [18,3,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-512 : ℤ) := by
  refine certified_endpoint [([16,3,1,1,1],-413),([18,1,1,1,1],-47),([18,3,1],52)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3964928x4172458,fact6x4063232x4172458,fact6x3276800x4172458,by simp⟩

theorem fact6x12713984x16689834 : directEndpoint [18,5,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (266 : ℤ) := by
  refine certified_endpoint [([16,5,1],214),([18,3,1],52)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3178496x4172458,fact6x3276800x4172458,by simp⟩

theorem fact6x63045632x66759338 : directEndpoint [18,5,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-2695 : ℤ) := by
  refine certified_endpoint [([16,5,1,1,1],-1917),([18,3,1,1,1],-512),([18,5,1],266)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15761408x16689834,fact6x15859712x16689834,fact6x12713984x16689834,by simp⟩

theorem fact6x15392x15018 : directEndpoint [6,5,1,1,1] [2,2,2,2,2,2,1,1] = (21 : ℤ) := by
  decide +kernel

theorem fact6x15488x15018 : directEndpoint [8,3,1,1,1] [2,2,2,2,2,2,1,1] = (35 : ℤ) := by
  decide +kernel

theorem fact6x12416x15018 : directEndpoint [8,5,1] [2,2,2,2,2,2,1,1] = (-14 : ℤ) := by
  decide +kernel

theorem fact6x61568x60074 : directEndpoint [8,5,1,1,1] [2,2,2,2,2,2,2,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([6,5,1,1,1],21),([8,3,1,1,1],35),([8,5,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15392x15018,fact6x15488x15018,fact6x12416x15018,by simp⟩

theorem fact6x15872x15018 : directEndpoint [10,1,1,1,1] [2,2,2,2,2,2,1,1] = (15 : ℤ) := by
  decide +kernel

theorem fact6x12800x15018 : directEndpoint [10,3,1] [2,2,2,2,2,2,1,1] = (-14 : ℤ) := by
  decide +kernel

theorem fact6x61952x60074 : directEndpoint [10,3,1,1,1] [2,2,2,2,2,2,2,1,1] = (64 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1],35),([10,1,1,1,1],15),([10,3,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15488x15018,fact6x15872x15018,fact6x12800x15018,by simp⟩

theorem fact6x49664x60074 : directEndpoint [10,5,1] [2,2,2,2,2,2,2,1,1] = (-28 : ℤ) := by
  decide +kernel

theorem fact6x246272x240298 : directEndpoint [10,5,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (162 : ℤ) := by
  refine certified_endpoint [([8,5,1,1,1],70),([10,3,1,1,1],64),([10,5,1],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61568x60074,fact6x61952x60074,fact6x49664x60074,by simp⟩

theorem fact6x63488x60074 : directEndpoint [12,1,1,1,1] [2,2,2,2,2,2,2,1,1] = (21 : ℤ) := by
  decide +kernel

theorem fact6x51200x60074 : directEndpoint [12,3,1] [2,2,2,2,2,2,2,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact6x247808x240298 : directEndpoint [12,3,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (105 : ℤ) := by
  refine certified_endpoint [([10,3,1,1,1],64),([12,1,1,1,1],21),([12,3,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61952x60074,fact6x63488x60074,fact6x51200x60074,by simp⟩

theorem fact6x198656x240298 : directEndpoint [12,5,1] [2,2,2,2,2,2,2,2,1,1] = (-48 : ℤ) := by
  decide +kernel

theorem fact6x985088x961194 : directEndpoint [12,5,1,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (315 : ℤ) := by
  refine certified_endpoint [([10,5,1,1,1],162),([12,3,1,1,1],105),([12,5,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x246272x240298,fact6x247808x240298,fact6x198656x240298,by simp⟩

theorem fact6x253952x240298 : directEndpoint [14,1,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (28 : ℤ) := by
  decide +kernel

theorem fact6x204800x240298 : directEndpoint [14,3,1] [2,2,2,2,2,2,2,2,1,1] = (-27 : ℤ) := by
  decide +kernel

theorem fact6x991232x961194 : directEndpoint [14,3,1,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (160 : ℤ) := by
  refine certified_endpoint [([12,3,1,1,1],105),([14,1,1,1,1],28),([14,3,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x247808x240298,fact6x253952x240298,fact6x204800x240298,by simp⟩

theorem fact6x794624x961194 : directEndpoint [14,5,1] [2,2,2,2,2,2,2,2,2,1,1] = (-75 : ℤ) := by
  refine certified_endpoint [([12,5,1],-48),([14,3,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x198656x240298,fact6x204800x240298,by simp⟩

theorem fact6x3940352x3844778 : directEndpoint [14,5,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (550 : ℤ) := by
  refine certified_endpoint [([12,5,1,1,1],315),([14,3,1,1,1],160),([14,5,1],-75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x985088x961194,fact6x991232x961194,fact6x794624x961194,by simp⟩

theorem fact6x1015808x961194 : directEndpoint [16,1,1,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact6x819200x961194 : directEndpoint [16,3,1] [2,2,2,2,2,2,2,2,2,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem fact6x3964928x3844778 : directEndpoint [16,3,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (231 : ℤ) := by
  refine certified_endpoint [([14,3,1,1,1],160),([16,1,1,1,1],36),([16,3,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x991232x961194,fact6x1015808x961194,fact6x819200x961194,by simp⟩

theorem fact6x3178496x3844778 : directEndpoint [16,5,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-110 : ℤ) := by
  refine certified_endpoint [([14,5,1],-75),([16,3,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x794624x961194,fact6x819200x961194,by simp⟩

theorem fact6x15761408x15379114 : directEndpoint [16,5,1,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (891 : ℤ) := by
  refine certified_endpoint [([14,5,1,1,1],550),([16,3,1,1,1],231),([16,5,1],-110)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3940352x3844778,fact6x3964928x3844778,fact6x3178496x3844778,by simp⟩

theorem fact6x917504x961194 : directEndpoint [18,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-9 : ℤ) := by
  decide +kernel

theorem fact6x4063232x3844778 : directEndpoint [18,1,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([16,1,1,1,1],36),([18,1,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x1015808x961194,fact6x917504x961194,by simp⟩

theorem fact6x3276800x3844778 : directEndpoint [18,3,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-44 : ℤ) := by
  decide +kernel

theorem fact6x15859712x15379114 : directEndpoint [18,3,1,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (320 : ℤ) := by
  refine certified_endpoint [([16,3,1,1,1],231),([18,1,1,1,1],45),([18,3,1],-44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3964928x3844778,fact6x4063232x3844778,fact6x3276800x3844778,by simp⟩

theorem fact6x12713984x15379114 : directEndpoint [18,5,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-154 : ℤ) := by
  refine certified_endpoint [([16,5,1],-110),([18,3,1],-44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3178496x3844778,fact6x3276800x3844778,by simp⟩

theorem fact6x63045632x61516458 : directEndpoint [18,5,1,1,1] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (1365 : ℤ) := by
  refine certified_endpoint [([16,5,1,1,1],891),([18,3,1,1,1],320),([18,5,1],-154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15761408x15379114,fact6x15859712x15379114,fact6x12713984x15379114,by simp⟩

theorem fact6x15392x16362 : directEndpoint [6,5,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-203 : ℤ) := by
  decide +kernel

theorem fact6x15488x16362 : directEndpoint [8,3,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-229 : ℤ) := by
  decide +kernel

theorem fact6x12416x16362 : directEndpoint [8,5,1] [2,2,2,1,1,1,1,1,1,1,1] = (202 : ℤ) := by
  decide +kernel

theorem fact6x61568x65450 : directEndpoint [8,5,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-634 : ℤ) := by
  refine certified_endpoint [([6,5,1,1,1],-203),([8,3,1,1,1],-229),([8,5,1],202)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15392x16362,fact6x15488x16362,fact6x12416x16362,by simp⟩

theorem fact6x15872x16362 : directEndpoint [10,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-25 : ℤ) := by
  decide +kernel

theorem fact6x12800x16362 : directEndpoint [10,3,1] [2,2,2,1,1,1,1,1,1,1,1] = (130 : ℤ) := by
  decide +kernel

theorem fact6x61952x65450 : directEndpoint [10,3,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-384 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1],-229),([10,1,1,1,1],-25),([10,3,1],130)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15488x16362,fact6x15872x16362,fact6x12800x16362,by simp⟩

theorem fact6x49664x65450 : directEndpoint [10,5,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (332 : ℤ) := by
  decide +kernel

theorem fact6x246272x261802 : directEndpoint [10,5,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1350 : ℤ) := by
  refine certified_endpoint [([8,5,1,1,1],-634),([10,3,1,1,1],-384),([10,5,1],332)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61568x65450,fact6x61952x65450,fact6x49664x65450,by simp⟩

theorem fact6x63488x65450 : directEndpoint [12,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-43 : ℤ) := by
  decide +kernel

theorem fact6x51200x65450 : directEndpoint [12,3,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (148 : ℤ) := by
  decide +kernel

theorem fact6x247808x261802 : directEndpoint [12,3,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-575 : ℤ) := by
  refine certified_endpoint [([10,3,1,1,1],-384),([12,1,1,1,1],-43),([12,3,1],148)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61952x65450,fact6x63488x65450,fact6x51200x65450,by simp⟩

theorem fact6x198656x261802 : directEndpoint [12,5,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (480 : ℤ) := by
  decide +kernel

theorem fact6x985088x1047210 : directEndpoint [12,5,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-2405 : ℤ) := by
  refine certified_endpoint [([10,5,1,1,1],-1350),([12,3,1,1,1],-575),([12,5,1],480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x246272x261802,fact6x247808x261802,fact6x198656x261802,by simp⟩

theorem fact6x253952x261802 : directEndpoint [14,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-60 : ℤ) := by
  decide +kernel

theorem fact6x204800x261802 : directEndpoint [14,3,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (165 : ℤ) := by
  decide +kernel

theorem fact6x991232x1047210 : directEndpoint [14,3,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-800 : ℤ) := by
  refine certified_endpoint [([12,3,1,1,1],-575),([14,1,1,1,1],-60),([14,3,1],165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x247808x261802,fact6x253952x261802,fact6x204800x261802,by simp⟩

theorem fact6x794624x1047210 : directEndpoint [14,5,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (645 : ℤ) := by
  refine certified_endpoint [([12,5,1],480),([14,3,1],165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x198656x261802,fact6x204800x261802,by simp⟩

theorem fact6x3940352x4188842 : directEndpoint [14,5,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-3850 : ℤ) := by
  refine certified_endpoint [([12,5,1,1,1],-2405),([14,3,1,1,1],-800),([14,5,1],645)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x985088x1047210,fact6x991232x1047210,fact6x794624x1047210,by simp⟩

theorem fact6x1015808x1047210 : directEndpoint [16,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-76 : ℤ) := by
  decide +kernel

theorem fact6x819200x1047210 : directEndpoint [16,3,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (181 : ℤ) := by
  decide +kernel

theorem fact6x3964928x4188842 : directEndpoint [16,3,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1057 : ℤ) := by
  refine certified_endpoint [([14,3,1,1,1],-800),([16,1,1,1,1],-76),([16,3,1],181)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x991232x1047210,fact6x1015808x1047210,fact6x819200x1047210,by simp⟩

theorem fact6x3178496x4188842 : directEndpoint [16,5,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (826 : ℤ) := by
  refine certified_endpoint [([14,5,1],645),([16,3,1],181)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x794624x1047210,fact6x819200x1047210,by simp⟩

theorem fact6x15761408x16755370 : directEndpoint [16,5,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-5733 : ℤ) := by
  refine certified_endpoint [([14,5,1,1,1],-3850),([16,3,1,1,1],-1057),([16,5,1],826)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3940352x4188842,fact6x3964928x4188842,fact6x3178496x4188842,by simp⟩

theorem fact6x917504x1047210 : directEndpoint [18,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem fact6x4063232x4188842 : directEndpoint [18,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-91 : ℤ) := by
  refine certified_endpoint [([16,1,1,1,1],-76),([18,1,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x1015808x1047210,fact6x917504x1047210,by simp⟩

theorem fact6x3276800x4188842 : directEndpoint [18,3,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (196 : ℤ) := by
  decide +kernel

theorem fact6x15859712x16755370 : directEndpoint [18,3,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1344 : ℤ) := by
  refine certified_endpoint [([16,3,1,1,1],-1057),([18,1,1,1,1],-91),([18,3,1],196)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3964928x4188842,fact6x4063232x4188842,fact6x3276800x4188842,by simp⟩

theorem fact6x12713984x16755370 : directEndpoint [18,5,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1022 : ℤ) := by
  refine certified_endpoint [([16,5,1],826),([18,3,1],196)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3178496x4188842,fact6x3276800x4188842,by simp⟩

theorem fact6x63045632x67021482 : directEndpoint [18,5,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-8099 : ℤ) := by
  refine certified_endpoint [([16,5,1,1,1],-5733),([18,3,1,1,1],-1344),([18,5,1],1022)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15761408x16755370,fact6x15859712x16755370,fact6x12713984x16755370,by simp⟩

theorem fact6x15392x16378 : directEndpoint [6,5,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (21 : ℤ) := by
  decide +kernel

theorem fact6x15488x16378 : directEndpoint [8,3,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (75 : ℤ) := by
  decide +kernel

theorem fact6x12416x16378 : directEndpoint [8,5,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (666 : ℤ) := by
  decide +kernel

theorem fact6x61568x65514 : directEndpoint [8,5,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-570 : ℤ) := by
  refine certified_endpoint [([6,5,1,1,1],21),([8,3,1,1,1],75),([8,5,1],666)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15392x16378,fact6x15488x16378,fact6x12416x16378,by simp⟩

theorem fact6x15872x16378 : directEndpoint [10,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (55 : ℤ) := by
  decide +kernel

theorem fact6x12800x16378 : directEndpoint [10,3,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (386 : ℤ) := by
  decide +kernel

theorem fact6x61952x65514 : directEndpoint [10,3,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-256 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1],75),([10,1,1,1,1],55),([10,3,1],386)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15488x16378,fact6x15872x16378,fact6x12800x16378,by simp⟩

theorem fact6x49664x65514 : directEndpoint [10,5,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (1052 : ℤ) := by
  decide +kernel

theorem fact6x246272x262058 : directEndpoint [10,5,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1878 : ℤ) := by
  refine certified_endpoint [([8,5,1,1,1],-570),([10,3,1,1,1],-256),([10,5,1],1052)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61568x65514,fact6x61952x65514,fact6x49664x65514,by simp⟩

theorem fact6x63488x65514 : directEndpoint [12,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (21 : ℤ) := by
  decide +kernel

theorem fact6x51200x65514 : directEndpoint [12,3,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (420 : ℤ) := by
  decide +kernel

theorem fact6x247808x262058 : directEndpoint [12,3,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-655 : ℤ) := by
  refine certified_endpoint [([10,3,1,1,1],-256),([12,1,1,1,1],21),([12,3,1],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61952x65514,fact6x63488x65514,fact6x51200x65514,by simp⟩

theorem fact6x198656x262058 : directEndpoint [12,5,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1472 : ℤ) := by
  decide +kernel

theorem fact6x985088x1048234 : directEndpoint [12,5,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-4005 : ℤ) := by
  refine certified_endpoint [([10,5,1,1,1],-1878),([12,3,1,1,1],-655),([12,5,1],1472)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x246272x262058,fact6x247808x262058,fact6x198656x262058,by simp⟩

theorem fact6x253952x262058 : directEndpoint [14,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-12 : ℤ) := by
  decide +kernel

theorem fact6x204800x262058 : directEndpoint [14,3,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (453 : ℤ) := by
  decide +kernel

theorem fact6x991232x1048234 : directEndpoint [14,3,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1120 : ℤ) := by
  refine certified_endpoint [([12,3,1,1,1],-655),([14,1,1,1,1],-12),([14,3,1],453)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x247808x262058,fact6x253952x262058,fact6x204800x262058,by simp⟩

theorem fact6x794624x1048234 : directEndpoint [14,5,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1925 : ℤ) := by
  refine certified_endpoint [([12,5,1],1472),([14,3,1],453)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x198656x262058,fact6x204800x262058,by simp⟩

theorem fact6x3940352x4192938 : directEndpoint [14,5,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-7050 : ℤ) := by
  refine certified_endpoint [([12,5,1,1,1],-4005),([14,3,1,1,1],-1120),([14,5,1],1925)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x985088x1048234,fact6x991232x1048234,fact6x794624x1048234,by simp⟩

theorem fact6x1015808x1048234 : directEndpoint [16,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-44 : ℤ) := by
  decide +kernel

theorem fact6x819200x1048234 : directEndpoint [16,3,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (485 : ℤ) := by
  decide +kernel

theorem fact6x3964928x4192938 : directEndpoint [16,3,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1649 : ℤ) := by
  refine certified_endpoint [([14,3,1,1,1],-1120),([16,1,1,1,1],-44),([16,3,1],485)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x991232x1048234,fact6x1015808x1048234,fact6x819200x1048234,by simp⟩

theorem fact6x3178496x4192938 : directEndpoint [16,5,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2410 : ℤ) := by
  refine certified_endpoint [([14,5,1],1925),([16,3,1],485)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x794624x1048234,fact6x819200x1048234,by simp⟩

theorem fact6x15761408x16771754 : directEndpoint [16,5,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-11109 : ℤ) := by
  refine certified_endpoint [([14,5,1,1,1],-7050),([16,3,1,1,1],-1649),([16,5,1],2410)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3940352x4192938,fact6x3964928x4192938,fact6x3178496x4192938,by simp⟩

theorem fact6x917504x1048234 : directEndpoint [18,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (31 : ℤ) := by
  decide +kernel

theorem fact6x4063232x4192938 : directEndpoint [18,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-75 : ℤ) := by
  refine certified_endpoint [([16,1,1,1,1],-44),([18,1,1],31)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x1015808x1048234,fact6x917504x1048234,by simp⟩

theorem fact6x3276800x4192938 : directEndpoint [18,3,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (516 : ℤ) := by
  decide +kernel

theorem fact6x15859712x16771754 : directEndpoint [18,3,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-2240 : ℤ) := by
  refine certified_endpoint [([16,3,1,1,1],-1649),([18,1,1,1,1],-75),([18,3,1],516)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3964928x4192938,fact6x4063232x4192938,fact6x3276800x4192938,by simp⟩

theorem fact6x12713984x16771754 : directEndpoint [18,5,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2926 : ℤ) := by
  refine certified_endpoint [([16,5,1],2410),([18,3,1],516)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3178496x4192938,fact6x3276800x4192938,by simp⟩

theorem fact6x63045632x67087018 : directEndpoint [18,5,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-16275 : ℤ) := by
  refine certified_endpoint [([16,5,1,1,1],-11109),([18,3,1,1,1],-2240),([18,5,1],2926)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15761408x16771754,fact6x15859712x16771754,fact6x12713984x16771754,by simp⟩

theorem fact6x15392x10922 : directEndpoint [6,5,1,1,1] [2,2,2,2,2,2,2] = (21 : ℤ) := by
  decide +kernel

theorem fact6x15488x10922 : directEndpoint [8,3,1,1,1] [2,2,2,2,2,2,2] = (35 : ℤ) := by
  decide +kernel

theorem fact6x12416x10922 : directEndpoint [8,5,1] [2,2,2,2,2,2,2] = (-14 : ℤ) := by
  decide +kernel

theorem fact6x61568x43690 : directEndpoint [8,5,1,1,1] [2,2,2,2,2,2,2,2] = (70 : ℤ) := by
  refine certified_endpoint [([6,5,1,1,1],21),([8,3,1,1,1],35),([8,5,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15392x10922,fact6x15488x10922,fact6x12416x10922,by simp⟩

theorem fact6x15872x10922 : directEndpoint [10,1,1,1,1] [2,2,2,2,2,2,2] = (15 : ℤ) := by
  decide +kernel

theorem fact6x12800x10922 : directEndpoint [10,3,1] [2,2,2,2,2,2,2] = (-14 : ℤ) := by
  decide +kernel

theorem fact6x61952x43690 : directEndpoint [10,3,1,1,1] [2,2,2,2,2,2,2,2] = (64 : ℤ) := by
  refine certified_endpoint [([8,3,1,1,1],35),([10,1,1,1,1],15),([10,3,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15488x10922,fact6x15872x10922,fact6x12800x10922,by simp⟩

theorem fact6x49664x43690 : directEndpoint [10,5,1] [2,2,2,2,2,2,2,2] = (-28 : ℤ) := by
  decide +kernel

theorem fact6x246272x174762 : directEndpoint [10,5,1,1,1] [2,2,2,2,2,2,2,2,2] = (162 : ℤ) := by
  refine certified_endpoint [([8,5,1,1,1],70),([10,3,1,1,1],64),([10,5,1],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61568x43690,fact6x61952x43690,fact6x49664x43690,by simp⟩

theorem fact6x63488x43690 : directEndpoint [12,1,1,1,1] [2,2,2,2,2,2,2,2] = (21 : ℤ) := by
  decide +kernel

theorem fact6x51200x43690 : directEndpoint [12,3,1] [2,2,2,2,2,2,2,2] = (-20 : ℤ) := by
  decide +kernel

theorem fact6x247808x174762 : directEndpoint [12,3,1,1,1] [2,2,2,2,2,2,2,2,2] = (105 : ℤ) := by
  refine certified_endpoint [([10,3,1,1,1],64),([12,1,1,1,1],21),([12,3,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61952x43690,fact6x63488x43690,fact6x51200x43690,by simp⟩

theorem fact6x198656x174762 : directEndpoint [12,5,1] [2,2,2,2,2,2,2,2,2] = (-48 : ℤ) := by
  decide +kernel

theorem fact6x985088x699050 : directEndpoint [12,5,1,1,1] [2,2,2,2,2,2,2,2,2,2] = (315 : ℤ) := by
  refine certified_endpoint [([10,5,1,1,1],162),([12,3,1,1,1],105),([12,5,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x246272x174762,fact6x247808x174762,fact6x198656x174762,by simp⟩

theorem fact6x253952x174762 : directEndpoint [14,1,1,1,1] [2,2,2,2,2,2,2,2,2] = (28 : ℤ) := by
  decide +kernel

theorem fact6x204800x174762 : directEndpoint [14,3,1] [2,2,2,2,2,2,2,2,2] = (-27 : ℤ) := by
  decide +kernel

theorem fact6x991232x699050 : directEndpoint [14,3,1,1,1] [2,2,2,2,2,2,2,2,2,2] = (160 : ℤ) := by
  refine certified_endpoint [([12,3,1,1,1],105),([14,1,1,1,1],28),([14,3,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x247808x174762,fact6x253952x174762,fact6x204800x174762,by simp⟩

theorem fact6x794624x699050 : directEndpoint [14,5,1] [2,2,2,2,2,2,2,2,2,2] = (-75 : ℤ) := by
  refine certified_endpoint [([12,5,1],-48),([14,3,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x198656x174762,fact6x204800x174762,by simp⟩

theorem fact6x3940352x2796202 : directEndpoint [14,5,1,1,1] [2,2,2,2,2,2,2,2,2,2,2] = (550 : ℤ) := by
  refine certified_endpoint [([12,5,1,1,1],315),([14,3,1,1,1],160),([14,5,1],-75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x985088x699050,fact6x991232x699050,fact6x794624x699050,by simp⟩

theorem fact6x1015808x699050 : directEndpoint [16,1,1,1,1] [2,2,2,2,2,2,2,2,2,2] = (36 : ℤ) := by
  decide +kernel

theorem fact6x819200x699050 : directEndpoint [16,3,1] [2,2,2,2,2,2,2,2,2,2] = (-35 : ℤ) := by
  decide +kernel

theorem fact6x3964928x2796202 : directEndpoint [16,3,1,1,1] [2,2,2,2,2,2,2,2,2,2,2] = (231 : ℤ) := by
  refine certified_endpoint [([14,3,1,1,1],160),([16,1,1,1,1],36),([16,3,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x991232x699050,fact6x1015808x699050,fact6x819200x699050,by simp⟩

theorem fact6x3178496x2796202 : directEndpoint [16,5,1] [2,2,2,2,2,2,2,2,2,2,2] = (-110 : ℤ) := by
  refine certified_endpoint [([14,5,1],-75),([16,3,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x794624x699050,fact6x819200x699050,by simp⟩

theorem fact6x15761408x11184810 : directEndpoint [16,5,1,1,1] [2,2,2,2,2,2,2,2,2,2,2,2] = (891 : ℤ) := by
  refine certified_endpoint [([14,5,1,1,1],550),([16,3,1,1,1],231),([16,5,1],-110)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3940352x2796202,fact6x3964928x2796202,fact6x3178496x2796202,by simp⟩

theorem fact6x917504x699050 : directEndpoint [18,1,1] [2,2,2,2,2,2,2,2,2,2] = (-9 : ℤ) := by
  decide +kernel

theorem fact6x4063232x2796202 : directEndpoint [18,1,1,1,1] [2,2,2,2,2,2,2,2,2,2,2] = (45 : ℤ) := by
  refine certified_endpoint [([16,1,1,1,1],36),([18,1,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x1015808x699050,fact6x917504x699050,by simp⟩

theorem fact6x3276800x2796202 : directEndpoint [18,3,1] [2,2,2,2,2,2,2,2,2,2,2] = (-44 : ℤ) := by
  decide +kernel

theorem fact6x15859712x11184810 : directEndpoint [18,3,1,1,1] [2,2,2,2,2,2,2,2,2,2,2,2] = (320 : ℤ) := by
  refine certified_endpoint [([16,3,1,1,1],231),([18,1,1,1,1],45),([18,3,1],-44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3964928x2796202,fact6x4063232x2796202,fact6x3276800x2796202,by simp⟩

theorem fact6x12713984x11184810 : directEndpoint [18,5,1] [2,2,2,2,2,2,2,2,2,2,2,2] = (-154 : ℤ) := by
  refine certified_endpoint [([16,5,1],-110),([18,3,1],-44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3178496x2796202,fact6x3276800x2796202,by simp⟩

theorem fact6x63045632x44739242 : directEndpoint [18,5,1,1,1] [2,2,2,2,2,2,2,2,2,2,2,2,2] = (1365 : ℤ) := by
  refine certified_endpoint [([16,5,1,1,1],891),([18,3,1,1,1],320),([18,5,1],-154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15761408x11184810,fact6x15859712x11184810,fact6x12713984x11184810,by simp⟩

theorem fact6x61504x64170 : directEndpoint [7,6,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x15424x16042 : directEndpoint [7,4,1,1,1] [2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x15616x16042 : directEndpoint [9,2,1,1,1] [2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x12544x16042 : directEndpoint [9,4,1] [2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x61696x64170 : directEndpoint [9,4,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([7,4,1,1,1],0),([9,2,1,1,1],0),([9,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15424x16042,fact6x15616x16042,fact6x12544x16042,by simp⟩

theorem fact6x49408x64170 : directEndpoint [9,6,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x246016x256682 : directEndpoint [9,6,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([7,6,1,1,1],0),([9,4,1,1,1],0),([9,6,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61504x64170,fact6x61696x64170,fact6x49408x64170,by simp⟩

theorem fact6x62464x64170 : directEndpoint [11,2,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x50176x64170 : directEndpoint [11,4,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x246784x256682 : directEndpoint [11,4,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([9,4,1,1,1],0),([11,2,1,1,1],0),([11,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61696x64170,fact6x62464x64170,fact6x50176x64170,by simp⟩

theorem fact6x197632x256682 : directEndpoint [11,6,1] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x984064x1026730 : directEndpoint [11,6,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([9,6,1,1,1],0),([11,4,1,1,1],0),([11,6,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x246016x256682,fact6x246784x256682,fact6x197632x256682,by simp⟩

theorem fact6x249856x256682 : directEndpoint [13,2,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x200704x256682 : directEndpoint [13,4,1] [2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x987136x1026730 : directEndpoint [13,4,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([11,4,1,1,1],0),([13,2,1,1,1],0),([13,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x246784x256682,fact6x249856x256682,fact6x200704x256682,by simp⟩

theorem fact6x790528x1026730 : directEndpoint [13,6,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x3936256x4106922 : directEndpoint [13,6,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([11,6,1,1,1],0),([13,4,1,1,1],0),([13,6,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x984064x1026730,fact6x987136x1026730,fact6x790528x1026730,by simp⟩

theorem fact6x999424x1026730 : directEndpoint [15,2,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x802816x1026730 : directEndpoint [15,4,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x3948544x4106922 : directEndpoint [15,4,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([13,4,1,1,1],0),([15,2,1,1,1],0),([15,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x987136x1026730,fact6x999424x1026730,fact6x802816x1026730,by simp⟩

theorem fact6x3162112x4106922 : directEndpoint [15,6,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([13,6,1],0),([15,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x790528x1026730,fact6x802816x1026730,by simp⟩

theorem fact6x15745024x16427690 : directEndpoint [15,6,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([13,6,1,1,1],0),([15,4,1,1,1],0),([15,6,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3936256x4106922,fact6x3948544x4106922,fact6x3162112x4106922,by simp⟩

theorem fact6x851968x1026730 : directEndpoint [17,2,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x3997696x4106922 : directEndpoint [17,2,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([15,2,1,1,1],0),([17,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x999424x1026730,fact6x851968x1026730,by simp⟩

theorem fact6x3211264x4106922 : directEndpoint [17,4,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x15794176x16427690 : directEndpoint [17,4,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([15,4,1,1,1],0),([17,2,1,1,1],0),([17,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3948544x4106922,fact6x3997696x4106922,fact6x3211264x4106922,by simp⟩

theorem fact6x12648448x16427690 : directEndpoint [17,6,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([15,6,1],0),([17,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3162112x4106922,fact6x3211264x4106922,by simp⟩

theorem fact6x62980096x65710762 : directEndpoint [17,6,1,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([15,6,1,1,1],0),([17,4,1,1,1],0),([17,6,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15745024x16427690,fact6x15794176x16427690,fact6x12648448x16427690,by simp⟩

theorem fact6x61504x65194 : directEndpoint [7,6,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-160 : ℤ) := by
  decide +kernel

theorem fact6x15424x16298 : directEndpoint [7,4,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (-128 : ℤ) := by
  decide +kernel

theorem fact6x15616x16298 : directEndpoint [9,2,1,1,1] [2,2,2,2,1,1,1,1,1,1] = (-64 : ℤ) := by
  decide +kernel

theorem fact6x12544x16298 : directEndpoint [9,4,1] [2,2,2,2,1,1,1,1,1,1] = (48 : ℤ) := by
  decide +kernel

theorem fact6x61696x65194 : directEndpoint [9,4,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([7,4,1,1,1],-128),([9,2,1,1,1],-64),([9,4,1],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15424x16298,fact6x15616x16298,fact6x12544x16298,by simp⟩

theorem fact6x49408x65194 : directEndpoint [9,6,1] [2,2,2,2,2,1,1,1,1,1,1] = (80 : ℤ) := by
  decide +kernel

theorem fact6x246016x260778 : directEndpoint [9,6,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-480 : ℤ) := by
  refine certified_endpoint [([7,6,1,1,1],-160),([9,4,1,1,1],-240),([9,6,1],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61504x65194,fact6x61696x65194,fact6x49408x65194,by simp⟩

theorem fact6x62464x65194 : directEndpoint [11,2,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-80 : ℤ) := by
  decide +kernel

theorem fact6x50176x65194 : directEndpoint [11,4,1] [2,2,2,2,2,1,1,1,1,1,1] = (64 : ℤ) := by
  decide +kernel

theorem fact6x246784x260778 : directEndpoint [11,4,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-384 : ℤ) := by
  refine certified_endpoint [([9,4,1,1,1],-240),([11,2,1,1,1],-80),([11,4,1],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61696x65194,fact6x62464x65194,fact6x50176x65194,by simp⟩

theorem fact6x197632x260778 : directEndpoint [11,6,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (144 : ℤ) := by
  decide +kernel

theorem fact6x984064x1043114 : directEndpoint [11,6,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1008 : ℤ) := by
  refine certified_endpoint [([9,6,1,1,1],-480),([11,4,1,1,1],-384),([11,6,1],144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x246016x260778,fact6x246784x260778,fact6x197632x260778,by simp⟩

theorem fact6x249856x260778 : directEndpoint [13,2,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-96 : ℤ) := by
  decide +kernel

theorem fact6x200704x260778 : directEndpoint [13,4,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (80 : ℤ) := by
  decide +kernel

theorem fact6x987136x1043114 : directEndpoint [13,4,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([11,4,1,1,1],-384),([13,2,1,1,1],-96),([13,4,1],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x246784x260778,fact6x249856x260778,fact6x200704x260778,by simp⟩

theorem fact6x790528x1043114 : directEndpoint [13,6,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (224 : ℤ) := by
  decide +kernel

theorem fact6x3936256x4172458 : directEndpoint [13,6,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1792 : ℤ) := by
  refine certified_endpoint [([11,6,1,1,1],-1008),([13,4,1,1,1],-560),([13,6,1],224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x984064x1043114,fact6x987136x1043114,fact6x790528x1043114,by simp⟩

theorem fact6x999424x1043114 : directEndpoint [15,2,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-112 : ℤ) := by
  decide +kernel

theorem fact6x802816x1043114 : directEndpoint [15,4,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (96 : ℤ) := by
  decide +kernel

theorem fact6x3948544x4172458 : directEndpoint [15,4,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-768 : ℤ) := by
  refine certified_endpoint [([13,4,1,1,1],-560),([15,2,1,1,1],-112),([15,4,1],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x987136x1043114,fact6x999424x1043114,fact6x802816x1043114,by simp⟩

theorem fact6x3162112x4172458 : directEndpoint [15,6,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (320 : ℤ) := by
  refine certified_endpoint [([13,6,1],224),([15,4,1],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x790528x1043114,fact6x802816x1043114,by simp⟩

theorem fact6x15745024x16689834 : directEndpoint [15,6,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-2880 : ℤ) := by
  refine certified_endpoint [([13,6,1,1,1],-1792),([15,4,1,1,1],-768),([15,6,1],320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3936256x4172458,fact6x3948544x4172458,fact6x3162112x4172458,by simp⟩

theorem fact6x851968x1043114 : directEndpoint [17,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem fact6x3997696x4172458 : directEndpoint [17,2,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-128 : ℤ) := by
  refine certified_endpoint [([15,2,1,1,1],-112),([17,2,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x999424x1043114,fact6x851968x1043114,by simp⟩

theorem fact6x3211264x4172458 : directEndpoint [17,4,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (112 : ℤ) := by
  decide +kernel

theorem fact6x15794176x16689834 : directEndpoint [17,4,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1008 : ℤ) := by
  refine certified_endpoint [([15,4,1,1,1],-768),([17,2,1,1,1],-128),([17,4,1],112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3948544x4172458,fact6x3997696x4172458,fact6x3211264x4172458,by simp⟩

theorem fact6x12648448x16689834 : directEndpoint [17,6,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (432 : ℤ) := by
  refine certified_endpoint [([15,6,1],320),([17,4,1],112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3162112x4172458,fact6x3211264x4172458,by simp⟩

theorem fact6x62980096x66759338 : directEndpoint [17,6,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-4320 : ℤ) := by
  refine certified_endpoint [([15,6,1,1,1],-2880),([17,4,1,1,1],-1008),([17,6,1],432)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15745024x16689834,fact6x15794176x16689834,fact6x12648448x16689834,by simp⟩

theorem fact6x61504x60074 : directEndpoint [7,6,1,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x15424x15018 : directEndpoint [7,4,1,1,1] [2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x15616x15018 : directEndpoint [9,2,1,1,1] [2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x12544x15018 : directEndpoint [9,4,1] [2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x61696x60074 : directEndpoint [9,4,1,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([7,4,1,1,1],0),([9,2,1,1,1],0),([9,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15424x15018,fact6x15616x15018,fact6x12544x15018,by simp⟩

theorem fact6x49408x60074 : directEndpoint [9,6,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x246016x240298 : directEndpoint [9,6,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([7,6,1,1,1],0),([9,4,1,1,1],0),([9,6,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61504x60074,fact6x61696x60074,fact6x49408x60074,by simp⟩

theorem fact6x62464x60074 : directEndpoint [11,2,1,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x50176x60074 : directEndpoint [11,4,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x246784x240298 : directEndpoint [11,4,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([9,4,1,1,1],0),([11,2,1,1,1],0),([11,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61696x60074,fact6x62464x60074,fact6x50176x60074,by simp⟩

theorem fact6x197632x240298 : directEndpoint [11,6,1] [2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x984064x961194 : directEndpoint [11,6,1,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([9,6,1,1,1],0),([11,4,1,1,1],0),([11,6,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x246016x240298,fact6x246784x240298,fact6x197632x240298,by simp⟩

theorem fact6x249856x240298 : directEndpoint [13,2,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x200704x240298 : directEndpoint [13,4,1] [2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x987136x961194 : directEndpoint [13,4,1,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([11,4,1,1,1],0),([13,2,1,1,1],0),([13,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x246784x240298,fact6x249856x240298,fact6x200704x240298,by simp⟩

theorem fact6x790528x961194 : directEndpoint [13,6,1] [2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x3936256x3844778 : directEndpoint [13,6,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([11,6,1,1,1],0),([13,4,1,1,1],0),([13,6,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x984064x961194,fact6x987136x961194,fact6x790528x961194,by simp⟩

theorem fact6x999424x961194 : directEndpoint [15,2,1,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x802816x961194 : directEndpoint [15,4,1] [2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x3948544x3844778 : directEndpoint [15,4,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([13,4,1,1,1],0),([15,2,1,1,1],0),([15,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x987136x961194,fact6x999424x961194,fact6x802816x961194,by simp⟩

theorem fact6x3162112x3844778 : directEndpoint [15,6,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([13,6,1],0),([15,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x790528x961194,fact6x802816x961194,by simp⟩

theorem fact6x15745024x15379114 : directEndpoint [15,6,1,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([13,6,1,1,1],0),([15,4,1,1,1],0),([15,6,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3936256x3844778,fact6x3948544x3844778,fact6x3162112x3844778,by simp⟩

theorem fact6x851968x961194 : directEndpoint [17,2,1] [2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x3997696x3844778 : directEndpoint [17,2,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([15,2,1,1,1],0),([17,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x999424x961194,fact6x851968x961194,by simp⟩

theorem fact6x3211264x3844778 : directEndpoint [17,4,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact6x15794176x15379114 : directEndpoint [17,4,1,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([15,4,1,1,1],0),([17,2,1,1,1],0),([17,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3948544x3844778,fact6x3997696x3844778,fact6x3211264x3844778,by simp⟩

theorem fact6x12648448x15379114 : directEndpoint [17,6,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([15,6,1],0),([17,4,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3162112x3844778,fact6x3211264x3844778,by simp⟩

theorem fact6x62980096x61516458 : directEndpoint [17,6,1,1,1] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([15,6,1,1,1],0),([17,4,1,1,1],0),([17,6,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15745024x15379114,fact6x15794176x15379114,fact6x12648448x15379114,by simp⟩

theorem fact6x61504x65450 : directEndpoint [7,6,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-384 : ℤ) := by
  decide +kernel

theorem fact6x15424x16362 : directEndpoint [7,4,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-256 : ℤ) := by
  decide +kernel

theorem fact6x15616x16362 : directEndpoint [9,2,1,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-128 : ℤ) := by
  decide +kernel

theorem fact6x12544x16362 : directEndpoint [9,4,1] [2,2,2,1,1,1,1,1,1,1,1] = (192 : ℤ) := by
  decide +kernel

theorem fact6x61696x65450 : directEndpoint [9,4,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-576 : ℤ) := by
  refine certified_endpoint [([7,4,1,1,1],-256),([9,2,1,1,1],-128),([9,4,1],192)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15424x16362,fact6x15616x16362,fact6x12544x16362,by simp⟩

theorem fact6x49408x65450 : directEndpoint [9,6,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (320 : ℤ) := by
  decide +kernel

theorem fact6x246016x261802 : directEndpoint [9,6,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1280 : ℤ) := by
  refine certified_endpoint [([7,6,1,1,1],-384),([9,4,1,1,1],-576),([9,6,1],320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61504x65450,fact6x61696x65450,fact6x49408x65450,by simp⟩

theorem fact6x62464x65450 : directEndpoint [11,2,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-192 : ℤ) := by
  decide +kernel

theorem fact6x50176x65450 : directEndpoint [11,4,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (256 : ℤ) := by
  decide +kernel

theorem fact6x246784x261802 : directEndpoint [11,4,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1024 : ℤ) := by
  refine certified_endpoint [([9,4,1,1,1],-576),([11,2,1,1,1],-192),([11,4,1],256)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61696x65450,fact6x62464x65450,fact6x50176x65450,by simp⟩

theorem fact6x197632x261802 : directEndpoint [11,6,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (576 : ℤ) := by
  decide +kernel

theorem fact6x984064x1047210 : directEndpoint [11,6,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-2880 : ℤ) := by
  refine certified_endpoint [([9,6,1,1,1],-1280),([11,4,1,1,1],-1024),([11,6,1],576)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x246016x261802,fact6x246784x261802,fact6x197632x261802,by simp⟩

theorem fact6x249856x261802 : directEndpoint [13,2,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-256 : ℤ) := by
  decide +kernel

theorem fact6x200704x261802 : directEndpoint [13,4,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (320 : ℤ) := by
  decide +kernel

theorem fact6x987136x1047210 : directEndpoint [13,4,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1600 : ℤ) := by
  refine certified_endpoint [([11,4,1,1,1],-1024),([13,2,1,1,1],-256),([13,4,1],320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x246784x261802,fact6x249856x261802,fact6x200704x261802,by simp⟩

theorem fact6x790528x1047210 : directEndpoint [13,6,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (896 : ℤ) := by
  decide +kernel

theorem fact6x3936256x4188842 : directEndpoint [13,6,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-5376 : ℤ) := by
  refine certified_endpoint [([11,6,1,1,1],-2880),([13,4,1,1,1],-1600),([13,6,1],896)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x984064x1047210,fact6x987136x1047210,fact6x790528x1047210,by simp⟩

theorem fact6x999424x1047210 : directEndpoint [15,2,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-320 : ℤ) := by
  decide +kernel

theorem fact6x802816x1047210 : directEndpoint [15,4,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (384 : ℤ) := by
  decide +kernel

theorem fact6x3948544x4188842 : directEndpoint [15,4,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-2304 : ℤ) := by
  refine certified_endpoint [([13,4,1,1,1],-1600),([15,2,1,1,1],-320),([15,4,1],384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x987136x1047210,fact6x999424x1047210,fact6x802816x1047210,by simp⟩

theorem fact6x3162112x4188842 : directEndpoint [15,6,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1280 : ℤ) := by
  refine certified_endpoint [([13,6,1],896),([15,4,1],384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x790528x1047210,fact6x802816x1047210,by simp⟩

theorem fact6x15745024x16755370 : directEndpoint [15,6,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-8960 : ℤ) := by
  refine certified_endpoint [([13,6,1,1,1],-5376),([15,4,1,1,1],-2304),([15,6,1],1280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3936256x4188842,fact6x3948544x4188842,fact6x3162112x4188842,by simp⟩

theorem fact6x851968x1047210 : directEndpoint [17,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (64 : ℤ) := by
  decide +kernel

theorem fact6x3997696x4188842 : directEndpoint [17,2,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-384 : ℤ) := by
  refine certified_endpoint [([15,2,1,1,1],-320),([17,2,1],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x999424x1047210,fact6x851968x1047210,by simp⟩

theorem fact6x3211264x4188842 : directEndpoint [17,4,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (448 : ℤ) := by
  decide +kernel

theorem fact6x15794176x16755370 : directEndpoint [17,4,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-3136 : ℤ) := by
  refine certified_endpoint [([15,4,1,1,1],-2304),([17,2,1,1,1],-384),([17,4,1],448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3948544x4188842,fact6x3997696x4188842,fact6x3211264x4188842,by simp⟩

theorem fact6x12648448x16755370 : directEndpoint [17,6,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1728 : ℤ) := by
  refine certified_endpoint [([15,6,1],1280),([17,4,1],448)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3162112x4188842,fact6x3211264x4188842,by simp⟩

theorem fact6x62980096x67021482 : directEndpoint [17,6,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-13824 : ℤ) := by
  refine certified_endpoint [([15,6,1,1,1],-8960),([17,4,1,1,1],-3136),([17,6,1],1728)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15745024x16755370,fact6x15794176x16755370,fact6x12648448x16755370,by simp⟩

private theorem ready54 : reuseEndpoint [(([18,5,1,1,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),-175),(([18,5,1,1,1],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),-2695),(([18,5,1,1,1],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),1365),(([18,5,1,1,1],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),-8099),(([18,5,1,1,1],[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]),-16275),(([18,5,1,1,1],[2,2,2,2,2,2,2,2,2,2,2,2,2]),1365),(([17,6,1,1,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),0),(([17,6,1,1,1],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),-4320),(([17,6,1,1,1],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),0),(([17,6,1,1,1],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),-13824)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x63045632x65710762,fact6x63045632x66759338,fact6x63045632x61516458,fact6x63045632x67021482,fact6x63045632x67087018,fact6x63045632x44739242,fact6x62980096x65710762,fact6x62980096x66759338,fact6x62980096x61516458,fact6x62980096x67021482,by simp⟩

theorem fact6x49280x64170 : directEndpoint [8,7,1] [2,2,2,2,2,2,1,1,1,1] = (6 : ℤ) := by
  decide +kernel

theorem fact6x245888x256682 : directEndpoint [8,7,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([8,5,1,1,1],-50),([8,7,1],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x61568x64170,fact6x49280x64170,by simp⟩

theorem fact6x197120x256682 : directEndpoint [10,7,1] [2,2,2,2,2,2,2,1,1,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact6x983552x1026730 : directEndpoint [10,7,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-160 : ℤ) := by
  refine certified_endpoint [([8,7,1,1,1],-56),([10,5,1,1,1],-90),([10,7,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x245888x256682,fact6x246272x256682,fact6x197120x256682,by simp⟩

theorem fact6x788480x1026730 : directEndpoint [12,7,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (22 : ℤ) := by
  refine certified_endpoint [([10,7,1],14),([12,5,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x197120x256682,fact6x198656x256682,by simp⟩

theorem fact6x3934208x4106922 : directEndpoint [12,7,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-315 : ℤ) := by
  refine certified_endpoint [([10,7,1,1,1],-160),([12,5,1,1,1],-133),([12,7,1],22)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x983552x1026730,fact6x985088x1026730,fact6x788480x1026730,by simp⟩

theorem fact6x3153920x4106922 : directEndpoint [14,7,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (27 : ℤ) := by
  refine certified_endpoint [([12,7,1],22),([14,5,1],5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x788480x1026730,fact6x794624x1026730,by simp⟩

theorem fact6x15736832x16427690 : directEndpoint [14,7,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-512 : ℤ) := by
  refine certified_endpoint [([12,7,1,1,1],-315),([14,5,1,1,1],-170),([14,7,1],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3934208x4106922,fact6x3940352x4106922,fact6x3153920x4106922,by simp⟩

theorem fact6x12615680x16427690 : directEndpoint [16,7,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (25 : ℤ) := by
  refine certified_endpoint [([14,7,1],27),([16,5,1],-2)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3153920x4106922,fact6x3178496x4106922,by simp⟩

theorem fact6x62947328x65710762 : directEndpoint [16,7,1,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-726 : ℤ) := by
  refine certified_endpoint [([14,7,1,1,1],-512),([16,5,1,1,1],-189),([16,7,1],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15736832x16427690,fact6x15761408x16427690,fact6x12615680x16427690,by simp⟩

private theorem ready55 : reuseEndpoint [(([16,7,1,1,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),-726)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x62947328x65710762,by simp⟩

theorem fact6x14880x16042 : directEndpoint [6,4,2,1,1] [2,2,2,2,2,1,1,1,1] = (18 : ℤ) := by
  decide +kernel

theorem fact6x14976x16042 : directEndpoint [8,2,2,1,1] [2,2,2,2,2,1,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem fact6x10368x16042 : directEndpoint [8,4,2] [2,2,2,2,2,1,1,1,1] = (28 : ℤ) := by
  decide +kernel

theorem fact6x59520x64170 : directEndpoint [8,4,2,1,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1],18),([8,2,2,1,1],10),([8,4,2],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14880x16042,fact6x14976x16042,fact6x10368x16042,by simp⟩

theorem fact6x10752x16042 : directEndpoint [10,2,2] [2,2,2,2,2,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem fact6x59904x64170 : directEndpoint [10,2,2,1,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([8,2,2,1,1],10),([10,1,1,1,1],-5),([10,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14976x16042,fact6x15872x16042,fact6x10752x16042,by simp⟩

theorem fact6x41472x64170 : directEndpoint [10,4,2] [2,2,2,2,2,2,1,1,1,1] = (60 : ℤ) := by
  decide +kernel

theorem fact6x238080x256682 : directEndpoint [10,4,2,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([8,4,2,1,1],0),([10,2,2,1,1],0),([10,4,2],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x59520x64170,fact6x59904x64170,fact6x41472x64170,by simp⟩

theorem fact6x43008x64170 : directEndpoint [12,2,2] [2,2,2,2,2,2,1,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem fact6x239616x256682 : directEndpoint [12,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-21 : ℤ) := by
  refine certified_endpoint [([10,2,2,1,1],0),([12,1,1,1,1],-3),([12,2,2],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x59904x64170,fact6x63488x64170,fact6x43008x64170,by simp⟩

theorem fact6x34816x64170 : directEndpoint [12,4] [2,2,2,2,2,2,1,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem fact6x165888x256682 : directEndpoint [12,4,2] [2,2,2,2,2,2,2,1,1,1,1] = (108 : ℤ) := by
  refine certified_endpoint [([10,4,2],60),([12,2,2],24),([12,4],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x41472x64170,fact6x43008x64170,fact6x34816x64170,by simp⟩

theorem fact6x952320x1026730 : directEndpoint [12,4,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-189 : ℤ) := by
  refine certified_endpoint [([10,4,2,1,1],-60),([12,2,2,1,1],-21),([12,4,2],108)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x238080x256682,fact6x239616x256682,fact6x165888x256682,by simp⟩

theorem fact6x172032x256682 : directEndpoint [14,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (35 : ℤ) := by
  decide +kernel

theorem fact6x958464x1026730 : directEndpoint [14,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([12,2,2,1,1],-21),([14,1,1,1,1],0),([14,2,2],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x239616x256682,fact6x253952x256682,fact6x172032x256682,by simp⟩

theorem fact6x139264x256682 : directEndpoint [14,4] [2,2,2,2,2,2,2,1,1,1,1] = (32 : ℤ) := by
  decide +kernel

theorem fact6x663552x1026730 : directEndpoint [14,4,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (175 : ℤ) := by
  refine certified_endpoint [([12,4,2],108),([14,2,2],35),([14,4],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x165888x256682,fact6x172032x256682,fact6x139264x256682,by simp⟩

theorem fact6x3809280x4106922 : directEndpoint [14,4,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-420 : ℤ) := by
  refine certified_endpoint [([12,4,2,1,1],-189),([14,2,2,1,1],-56),([14,4,2],175)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x952320x1026730,fact6x958464x1026730,fact6x663552x1026730,by simp⟩

theorem fact6x688128x1026730 : directEndpoint [16,2,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  decide +kernel

theorem fact6x3833856x4106922 : directEndpoint [16,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-108 : ℤ) := by
  refine certified_endpoint [([14,2,2,1,1],-56),([16,1,1,1,1],4),([16,2,2],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x958464x1026730,fact6x1015808x1026730,fact6x688128x1026730,by simp⟩

theorem fact6x557056x1026730 : directEndpoint [16,4] [2,2,2,2,2,2,2,2,1,1,1,1] = (41 : ℤ) := by
  decide +kernel

theorem fact6x2654208x4106922 : directEndpoint [16,4,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (264 : ℤ) := by
  refine certified_endpoint [([14,4,2],175),([16,2,2],48),([16,4],41)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x663552x1026730,fact6x688128x1026730,fact6x557056x1026730,by simp⟩

theorem fact6x15237120x16427690 : directEndpoint [16,4,2,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-792 : ℤ) := by
  refine certified_endpoint [([14,4,2,1,1],-420),([16,2,2,1,1],-108),([16,4,2],264)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3809280x4106922,fact6x3833856x4106922,fact6x2654208x4106922,by simp⟩

theorem fact6x655360x1026730 : directEndpoint [18,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem fact6x2752512x4106922 : directEndpoint [18,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (63 : ℤ) := by
  refine certified_endpoint [([16,2,2],48),([18,1,1],-5),([18,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x688128x1026730,fact6x917504x1026730,fact6x655360x1026730,by simp⟩

theorem fact6x15335424x16427690 : directEndpoint [18,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-180 : ℤ) := by
  refine certified_endpoint [([16,2,2,1,1],-108),([18,1,1,1,1],9),([18,2,2],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3833856x4106922,fact6x4063232x4106922,fact6x2752512x4106922,by simp⟩

theorem fact6x2228224x4106922 : directEndpoint [18,4] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (51 : ℤ) := by
  decide +kernel

theorem fact6x10616832x16427690 : directEndpoint [18,4,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (378 : ℤ) := by
  refine certified_endpoint [([16,4,2],264),([18,2,2],63),([18,4],51)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x2654208x4106922,fact6x2752512x4106922,fact6x2228224x4106922,by simp⟩

theorem fact6x60948480x65710762 : directEndpoint [18,4,2,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-1350 : ℤ) := by
  refine certified_endpoint [([16,4,2,1,1],-792),([18,2,2,1,1],-180),([18,4,2],378)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15237120x16427690,fact6x15335424x16427690,fact6x10616832x16427690,by simp⟩

theorem fact6x14880x16298 : directEndpoint [6,4,2,1,1] [2,2,2,2,1,1,1,1,1,1] = (-54 : ℤ) := by
  decide +kernel

theorem fact6x14976x16298 : directEndpoint [8,2,2,1,1] [2,2,2,2,1,1,1,1,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact6x10368x16298 : directEndpoint [8,4,2] [2,2,2,2,1,1,1,1,1,1] = (60 : ℤ) := by
  decide +kernel

theorem fact6x59520x65194 : directEndpoint [8,4,2,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-100 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1],-54),([8,2,2,1,1],14),([8,4,2],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14880x16298,fact6x14976x16298,fact6x10368x16298,by simp⟩

theorem fact6x10752x16298 : directEndpoint [10,2,2] [2,2,2,2,1,1,1,1,1,1] = (13 : ℤ) := by
  decide +kernel

theorem fact6x59904x65194 : directEndpoint [10,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (30 : ℤ) := by
  refine certified_endpoint [([8,2,2,1,1],14),([10,1,1,1,1],-29),([10,2,2],13)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14976x16298,fact6x15872x16298,fact6x10752x16298,by simp⟩

theorem fact6x41472x65194 : directEndpoint [10,4,2] [2,2,2,2,2,1,1,1,1,1,1] = (110 : ℤ) := by
  decide +kernel

theorem fact6x238080x260778 : directEndpoint [10,4,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-180 : ℤ) := by
  refine certified_endpoint [([8,4,2,1,1],-100),([10,2,2,1,1],30),([10,4,2],110)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x59520x65194,fact6x59904x65194,fact6x41472x65194,by simp⟩

theorem fact6x43008x65194 : directEndpoint [12,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact6x239616x260778 : directEndpoint [12,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([10,2,2,1,1],30),([12,1,1,1,1],-35),([12,2,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x59904x65194,fact6x63488x65194,fact6x43008x65194,by simp⟩

theorem fact6x34816x65194 : directEndpoint [12,4] [2,2,2,2,2,1,1,1,1,1,1] = (50 : ℤ) := by
  decide +kernel

theorem fact6x165888x260778 : directEndpoint [12,4,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([10,4,2],110),([12,2,2],20),([12,4],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x41472x65194,fact6x43008x65194,fact6x34816x65194,by simp⟩

theorem fact6x952320x1043114 : directEndpoint [12,4,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-315 : ℤ) := by
  refine certified_endpoint [([10,4,2,1,1],-180),([12,2,2,1,1],45),([12,4,2],180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x238080x260778,fact6x239616x260778,fact6x165888x260778,by simp⟩

theorem fact6x172032x260778 : directEndpoint [14,2,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (29 : ℤ) := by
  decide +kernel

theorem fact6x958464x1043114 : directEndpoint [14,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([12,2,2,1,1],45),([14,1,1,1,1],-40),([14,2,2],29)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x239616x260778,fact6x253952x260778,fact6x172032x260778,by simp⟩

theorem fact6x139264x260778 : directEndpoint [14,4] [2,2,2,2,2,2,1,1,1,1,1,1] = (64 : ℤ) := by
  decide +kernel

theorem fact6x663552x1043114 : directEndpoint [14,4,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (273 : ℤ) := by
  refine certified_endpoint [([12,4,2],180),([14,2,2],29),([14,4],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x165888x260778,fact6x172032x260778,fact6x139264x260778,by simp⟩

theorem fact6x3809280x4172458 : directEndpoint [14,4,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-532 : ℤ) := by
  refine certified_endpoint [([12,4,2,1,1],-315),([14,2,2,1,1],56),([14,4,2],273)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x952320x1043114,fact6x958464x1043114,fact6x663552x1043114,by simp⟩

theorem fact6x688128x1043114 : directEndpoint [16,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (40 : ℤ) := by
  decide +kernel

theorem fact6x3833856x4172458 : directEndpoint [16,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([14,2,2,1,1],56),([16,1,1,1,1],-44),([16,2,2],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x958464x1043114,fact6x1015808x1043114,fact6x688128x1043114,by simp⟩

theorem fact6x557056x1043114 : directEndpoint [16,4] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (79 : ℤ) := by
  decide +kernel

theorem fact6x2654208x4172458 : directEndpoint [16,4,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (392 : ℤ) := by
  refine certified_endpoint [([14,4,2],273),([16,2,2],40),([16,4],79)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x663552x1043114,fact6x688128x1043114,fact6x557056x1043114,by simp⟩

theorem fact6x15237120x16689834 : directEndpoint [16,4,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-864 : ℤ) := by
  refine certified_endpoint [([14,4,2,1,1],-532),([16,2,2,1,1],60),([16,4,2],392)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3809280x4172458,fact6x3833856x4172458,fact6x2654208x4172458,by simp⟩

theorem fact6x655360x1043114 : directEndpoint [18,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem fact6x2752512x4172458 : directEndpoint [18,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (53 : ℤ) := by
  refine certified_endpoint [([16,2,2],40),([18,1,1],3),([18,2],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x688128x1043114,fact6x917504x1043114,fact6x655360x1043114,by simp⟩

theorem fact6x15335424x16689834 : directEndpoint [18,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (54 : ℤ) := by
  refine certified_endpoint [([16,2,2,1,1],60),([18,1,1,1,1],-47),([18,2,2],53)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3833856x4172458,fact6x4063232x4172458,fact6x2752512x4172458,by simp⟩

theorem fact6x2228224x4172458 : directEndpoint [18,4] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (95 : ℤ) := by
  decide +kernel

theorem fact6x10616832x16689834 : directEndpoint [18,4,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (540 : ℤ) := by
  refine certified_endpoint [([16,4,2],392),([18,2,2],53),([18,4],95)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x2654208x4172458,fact6x2752512x4172458,fact6x2228224x4172458,by simp⟩

theorem fact6x60948480x66759338 : directEndpoint [18,4,2,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1350 : ℤ) := by
  refine certified_endpoint [([16,4,2,1,1],-864),([18,2,2,1,1],54),([18,4,2],540)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15237120x16689834,fact6x15335424x16689834,fact6x10616832x16689834,by simp⟩

theorem fact6x14880x15018 : directEndpoint [6,4,2,1,1] [2,2,2,2,2,2,1,1] = (-54 : ℤ) := by
  decide +kernel

theorem fact6x14976x15018 : directEndpoint [8,2,2,1,1] [2,2,2,2,2,2,1,1] = (-50 : ℤ) := by
  decide +kernel

theorem fact6x10368x15018 : directEndpoint [8,4,2] [2,2,2,2,2,2,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact6x59520x60074 : directEndpoint [8,4,2,1,1] [2,2,2,2,2,2,2,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1],-54),([8,2,2,1,1],-50),([8,4,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14880x15018,fact6x14976x15018,fact6x10368x15018,by simp⟩

theorem fact6x10752x15018 : directEndpoint [10,2,2] [2,2,2,2,2,2,1,1] = (25 : ℤ) := by
  decide +kernel

theorem fact6x59904x60074 : directEndpoint [10,2,2,1,1] [2,2,2,2,2,2,2,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([8,2,2,1,1],-50),([10,1,1,1,1],15),([10,2,2],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14976x15018,fact6x15872x15018,fact6x10752x15018,by simp⟩

theorem fact6x41472x60074 : directEndpoint [10,4,2] [2,2,2,2,2,2,2,1,1] = (70 : ℤ) := by
  decide +kernel

theorem fact6x238080x240298 : directEndpoint [10,4,2,1,1] [2,2,2,2,2,2,2,2,1,1] = (-300 : ℤ) := by
  refine certified_endpoint [([8,4,2,1,1],-140),([10,2,2,1,1],-90),([10,4,2],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x59520x60074,fact6x59904x60074,fact6x41472x60074,by simp⟩

theorem fact6x43008x60074 : directEndpoint [12,2,2] [2,2,2,2,2,2,2,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact6x239616x240298 : directEndpoint [12,2,2,1,1] [2,2,2,2,2,2,2,2,1,1] = (-147 : ℤ) := by
  refine certified_endpoint [([10,2,2,1,1],-90),([12,1,1,1,1],21),([12,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x59904x60074,fact6x63488x60074,fact6x43008x60074,by simp⟩

theorem fact6x34816x60074 : directEndpoint [12,4] [2,2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact6x165888x240298 : directEndpoint [12,4,2] [2,2,2,2,2,2,2,2,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([10,4,2],70),([12,2,2],36),([12,4],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x41472x60074,fact6x43008x60074,fact6x34816x60074,by simp⟩

theorem fact6x952320x961194 : directEndpoint [12,4,2,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-567 : ℤ) := by
  refine certified_endpoint [([10,4,2,1,1],-300),([12,2,2,1,1],-147),([12,4,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x238080x240298,fact6x239616x240298,fact6x165888x240298,by simp⟩

theorem fact6x172032x240298 : directEndpoint [14,2,2] [2,2,2,2,2,2,2,2,1,1] = (49 : ℤ) := by
  decide +kernel

theorem fact6x958464x961194 : directEndpoint [14,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-224 : ℤ) := by
  refine certified_endpoint [([12,2,2,1,1],-147),([14,1,1,1,1],28),([14,2,2],49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x239616x240298,fact6x253952x240298,fact6x172032x240298,by simp⟩

theorem fact6x139264x240298 : directEndpoint [14,4] [2,2,2,2,2,2,2,2,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact6x663552x961194 : directEndpoint [14,4,2] [2,2,2,2,2,2,2,2,2,1,1] = (189 : ℤ) := by
  refine certified_endpoint [([12,4,2],120),([14,2,2],49),([14,4],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x165888x240298,fact6x172032x240298,fact6x139264x240298,by simp⟩

theorem fact6x3809280x3844778 : directEndpoint [14,4,2,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-980 : ℤ) := by
  refine certified_endpoint [([12,4,2,1,1],-567),([14,2,2,1,1],-224),([14,4,2],189)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x952320x961194,fact6x958464x961194,fact6x663552x961194,by simp⟩

theorem fact6x688128x961194 : directEndpoint [16,2,2] [2,2,2,2,2,2,2,2,2,1,1] = (64 : ℤ) := by
  decide +kernel

theorem fact6x3833856x3844778 : directEndpoint [16,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-324 : ℤ) := by
  refine certified_endpoint [([14,2,2,1,1],-224),([16,1,1,1,1],36),([16,2,2],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x958464x961194,fact6x1015808x961194,fact6x688128x961194,by simp⟩

theorem fact6x557056x961194 : directEndpoint [16,4] [2,2,2,2,2,2,2,2,2,1,1] = (27 : ℤ) := by
  decide +kernel

theorem fact6x2654208x3844778 : directEndpoint [16,4,2] [2,2,2,2,2,2,2,2,2,2,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([14,4,2],189),([16,2,2],64),([16,4],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x663552x961194,fact6x688128x961194,fact6x557056x961194,by simp⟩

theorem fact6x15237120x15379114 : directEndpoint [16,4,2,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-1584 : ℤ) := by
  refine certified_endpoint [([14,4,2,1,1],-980),([16,2,2,1,1],-324),([16,4,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3809280x3844778,fact6x3833856x3844778,fact6x2654208x3844778,by simp⟩

theorem fact6x655360x961194 : directEndpoint [18,2] [2,2,2,2,2,2,2,2,2,1,1] = (8 : ℤ) := by
  decide +kernel

theorem fact6x2752512x3844778 : directEndpoint [18,2,2] [2,2,2,2,2,2,2,2,2,2,1,1] = (81 : ℤ) := by
  refine certified_endpoint [([16,2,2],64),([18,1,1],-9),([18,2],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x688128x961194,fact6x917504x961194,fact6x655360x961194,by simp⟩

theorem fact6x15335424x15379114 : directEndpoint [18,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-450 : ℤ) := by
  refine certified_endpoint [([16,2,2,1,1],-324),([18,1,1,1,1],45),([18,2,2],81)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3833856x3844778,fact6x4063232x3844778,fact6x2752512x3844778,by simp⟩

theorem fact6x2228224x3844778 : directEndpoint [18,4] [2,2,2,2,2,2,2,2,2,2,1,1] = (35 : ℤ) := by
  decide +kernel

theorem fact6x10616832x15379114 : directEndpoint [18,4,2] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (396 : ℤ) := by
  refine certified_endpoint [([16,4,2],280),([18,2,2],81),([18,4],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x2654208x3844778,fact6x2752512x3844778,fact6x2228224x3844778,by simp⟩

theorem fact6x60948480x61516458 : directEndpoint [18,4,2,1,1] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (-2430 : ℤ) := by
  refine certified_endpoint [([16,4,2,1,1],-1584),([18,2,2,1,1],-450),([18,4,2],396)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15237120x15379114,fact6x15335424x15379114,fact6x10616832x15379114,by simp⟩

theorem fact6x14880x16362 : directEndpoint [6,4,2,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-270 : ℤ) := by
  decide +kernel

theorem fact6x14976x16362 : directEndpoint [8,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-182 : ℤ) := by
  decide +kernel

theorem fact6x10368x16362 : directEndpoint [8,4,2] [2,2,2,1,1,1,1,1,1,1,1] = (228 : ℤ) := by
  decide +kernel

theorem fact6x59520x65450 : directEndpoint [8,4,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-680 : ℤ) := by
  refine certified_endpoint [([6,4,2,1,1],-270),([8,2,2,1,1],-182),([8,4,2],228)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14880x16362,fact6x14976x16362,fact6x10368x16362,by simp⟩

theorem fact6x10752x16362 : directEndpoint [10,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (59 : ℤ) := by
  decide +kernel

theorem fact6x59904x65450 : directEndpoint [10,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-216 : ℤ) := by
  refine certified_endpoint [([8,2,2,1,1],-182),([10,1,1,1,1],-25),([10,2,2],59)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14976x16362,fact6x15872x16362,fact6x10752x16362,by simp⟩

theorem fact6x41472x65450 : directEndpoint [10,4,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (364 : ℤ) := by
  decide +kernel

theorem fact6x238080x261802 : directEndpoint [10,4,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1260 : ℤ) := by
  refine certified_endpoint [([8,4,2,1,1],-680),([10,2,2,1,1],-216),([10,4,2],364)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x59520x65450,fact6x59904x65450,fact6x41472x65450,by simp⟩

theorem fact6x43008x65450 : directEndpoint [12,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (64 : ℤ) := by
  decide +kernel

theorem fact6x239616x261802 : directEndpoint [12,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-237 : ℤ) := by
  refine certified_endpoint [([10,2,2,1,1],-216),([12,1,1,1,1],-43),([12,2,2],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x59904x65450,fact6x63488x65450,fact6x43008x65450,by simp⟩

theorem fact6x34816x65450 : directEndpoint [12,4] [2,2,2,2,1,1,1,1,1,1,1,1] = (100 : ℤ) := by
  decide +kernel

theorem fact6x165888x261802 : directEndpoint [12,4,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (528 : ℤ) := by
  refine certified_endpoint [([10,4,2],364),([12,2,2],64),([12,4],100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x41472x65450,fact6x43008x65450,fact6x34816x65450,by simp⟩

theorem fact6x952320x1047210 : directEndpoint [12,4,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-2025 : ℤ) := by
  refine certified_endpoint [([10,4,2,1,1],-1260),([12,2,2,1,1],-237),([12,4,2],528)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x238080x261802,fact6x239616x261802,fact6x165888x261802,by simp⟩

theorem fact6x172032x261802 : directEndpoint [14,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (71 : ℤ) := by
  decide +kernel

theorem fact6x958464x1047210 : directEndpoint [14,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-248 : ℤ) := by
  refine certified_endpoint [([12,2,2,1,1],-237),([14,1,1,1,1],-60),([14,2,2],71)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x239616x261802,fact6x253952x261802,fact6x172032x261802,by simp⟩

theorem fact6x139264x261802 : directEndpoint [14,4] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (124 : ℤ) := by
  decide +kernel

theorem fact6x663552x1047210 : directEndpoint [14,4,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (723 : ℤ) := by
  refine certified_endpoint [([12,4,2],528),([14,2,2],71),([14,4],124)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x165888x261802,fact6x172032x261802,fact6x139264x261802,by simp⟩

theorem fact6x3809280x4188842 : directEndpoint [14,4,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-2996 : ℤ) := by
  refine certified_endpoint [([12,4,2,1,1],-2025),([14,2,2,1,1],-248),([14,4,2],723)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x952320x1047210,fact6x958464x1047210,fact6x663552x1047210,by simp⟩

theorem fact6x688128x1047210 : directEndpoint [16,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (80 : ℤ) := by
  decide +kernel

theorem fact6x3833856x4188842 : directEndpoint [16,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-252 : ℤ) := by
  refine certified_endpoint [([14,2,2,1,1],-248),([16,1,1,1,1],-76),([16,2,2],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x958464x1047210,fact6x1015808x1047210,fact6x688128x1047210,by simp⟩

theorem fact6x557056x1047210 : directEndpoint [16,4] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (149 : ℤ) := by
  decide +kernel

theorem fact6x2654208x4188842 : directEndpoint [16,4,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (952 : ℤ) := by
  refine certified_endpoint [([14,4,2],723),([16,2,2],80),([16,4],149)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x663552x1047210,fact6x688128x1047210,fact6x557056x1047210,by simp⟩

theorem fact6x15237120x16755370 : directEndpoint [16,4,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-4200 : ℤ) := by
  refine certified_endpoint [([14,4,2,1,1],-2996),([16,2,2,1,1],-252),([16,4,2],952)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3809280x4188842,fact6x3833856x4188842,fact6x2654208x4188842,by simp⟩

theorem fact6x655360x1047210 : directEndpoint [18,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (26 : ℤ) := by
  decide +kernel

theorem fact6x2752512x4188842 : directEndpoint [18,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (91 : ℤ) := by
  refine certified_endpoint [([16,2,2],80),([18,1,1],15),([18,2],26)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x688128x1047210,fact6x917504x1047210,fact6x655360x1047210,by simp⟩

theorem fact6x15335424x16755370 : directEndpoint [18,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-252 : ℤ) := by
  refine certified_endpoint [([16,2,2,1,1],-252),([18,1,1,1,1],-91),([18,2,2],91)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3833856x4188842,fact6x4063232x4188842,fact6x2752512x4188842,by simp⟩

theorem fact6x2228224x4188842 : directEndpoint [18,4] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (175 : ℤ) := by
  decide +kernel

theorem fact6x10616832x16755370 : directEndpoint [18,4,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1218 : ℤ) := by
  refine certified_endpoint [([16,4,2],952),([18,2,2],91),([18,4],175)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x2654208x4188842,fact6x2752512x4188842,fact6x2228224x4188842,by simp⟩

theorem fact6x60948480x67021482 : directEndpoint [18,4,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-5670 : ℤ) := by
  refine certified_endpoint [([16,4,2,1,1],-4200),([18,2,2,1,1],-252),([18,4,2],1218)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x15237120x16755370,fact6x15335424x16755370,fact6x10616832x16755370,by simp⟩

private theorem ready57 : reuseEndpoint [(([18,4,2,1,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),-1350),(([18,4,2,1,1],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),-1350),(([18,4,2,1,1],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),-2430),(([18,4,2,1,1],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),-5670)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x60948480x65710762,fact6x60948480x66759338,fact6x60948480x61516458,fact6x60948480x67021482,by simp⟩

theorem fact6x14624x16042 : directEndpoint [6,3,3,1,1] [2,2,2,2,2,1,1,1,1] = (-48 : ℤ) := by
  decide +kernel

theorem fact6x9344x16042 : directEndpoint [8,3,3] [2,2,2,2,2,1,1,1,1] = (-3 : ℤ) := by
  decide +kernel

theorem fact6x58496x64170 : directEndpoint [8,3,3,1,1] [2,2,2,2,2,2,1,1,1,1] = (-80 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1],-48),([8,2,2,1,1],10),([8,3,1,1,1],-25),([8,3,3],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14624x16042,fact6x14976x16042,fact6x15488x16042,fact6x9344x16042,by simp⟩

theorem fact6x37376x64170 : directEndpoint [10,3,3] [2,2,2,2,2,2,1,1,1,1] = (-16 : ℤ) := by
  decide +kernel

theorem fact6x233984x256682 : directEndpoint [10,3,3,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-96 : ℤ) := by
  refine certified_endpoint [([8,3,3,1,1],-80),([10,2,2,1,1],0),([10,3,1,1,1],-32),([10,3,3],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x58496x64170,fact6x59904x64170,fact6x61952x64170,fact6x37376x64170,by simp⟩

theorem fact6x149504x256682 : directEndpoint [12,3,3] [2,2,2,2,2,2,2,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([10,3,3],-16),([12,2,2],24),([12,3,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x37376x64170,fact6x43008x64170,fact6x51200x64170,by simp⟩

theorem fact6x935936x1026730 : directEndpoint [12,3,3,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([10,3,3,1,1],-96),([12,2,2,1,1],-21),([12,3,1,1,1],-35),([12,3,3],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x233984x256682,fact6x239616x256682,fact6x247808x256682,fact6x149504x256682,by simp⟩

theorem fact6x598016x1026730 : directEndpoint [14,3,3] [2,2,2,2,2,2,2,2,1,1,1,1] = (-78 : ℤ) := by
  refine certified_endpoint [([12,3,3],-40),([14,2,2],35),([14,3,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x149504x256682,fact6x172032x256682,fact6x204800x256682,by simp⟩

theorem fact6x3743744x4106922 : directEndpoint [14,3,3,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (32 : ℤ) := by
  refine certified_endpoint [([12,3,3,1,1],-70),([14,2,2,1,1],-56),([14,3,1,1,1],-32),([14,3,3],-78)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x935936x1026730,fact6x958464x1026730,fact6x991232x1026730,fact6x598016x1026730,by simp⟩

theorem fact6x2392064x4106922 : directEndpoint [16,3,3] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-133 : ℤ) := by
  refine certified_endpoint [([14,3,3],-78),([16,2,2],48),([16,3,1],-7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x598016x1026730,fact6x688128x1026730,fact6x819200x1026730,by simp⟩

theorem fact6x14974976x16427690 : directEndpoint [16,3,3,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([14,3,3,1,1],32),([16,2,2,1,1],-108),([16,3,1,1,1],-21),([16,3,3],-133)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3743744x4106922,fact6x3833856x4106922,fact6x3964928x4106922,fact6x2392064x4106922,by simp⟩

theorem fact6x9568256x16427690 : directEndpoint [18,3,3] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-208 : ℤ) := by
  refine certified_endpoint [([16,3,3],-133),([18,2,2],63),([18,3,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x2392064x4106922,fact6x2752512x4106922,fact6x3276800x4106922,by simp⟩

theorem fact6x59899904x65710762 : directEndpoint [18,3,3,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (640 : ℤ) := by
  refine certified_endpoint [([16,3,3,1,1],252),([18,2,2,1,1],-180),([18,3,1,1,1],0),([18,3,3],-208)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14974976x16427690,fact6x15335424x16427690,fact6x15859712x16427690,fact6x9568256x16427690,by simp⟩

theorem fact6x14624x16298 : directEndpoint [6,3,3,1,1] [2,2,2,2,1,1,1,1,1,1] = (-80 : ℤ) := by
  decide +kernel

theorem fact6x9344x16298 : directEndpoint [8,3,3] [2,2,2,2,1,1,1,1,1,1] = (39 : ℤ) := by
  decide +kernel

theorem fact6x58496x65194 : directEndpoint [8,3,3,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-230 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1],-80),([8,2,2,1,1],14),([8,3,1,1,1],-97),([8,3,3],39)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14624x16298,fact6x14976x16298,fact6x15488x16298,fact6x9344x16298,by simp⟩

theorem fact6x37376x65194 : directEndpoint [10,3,3] [2,2,2,2,2,1,1,1,1,1,1] = (60 : ℤ) := by
  decide +kernel

theorem fact6x233984x260778 : directEndpoint [10,3,3,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-480 : ℤ) := by
  refine certified_endpoint [([8,3,3,1,1],-230),([10,2,2,1,1],30),([10,3,1,1,1],-160),([10,3,3],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x58496x65194,fact6x59904x65194,fact6x61952x65194,fact6x37376x65194,by simp⟩

theorem fact6x149504x260778 : directEndpoint [12,3,3] [2,2,2,2,2,2,1,1,1,1,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([10,3,3],60),([12,2,2],20),([12,3,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x37376x65194,fact6x43008x65194,fact6x51200x65194,by simp⟩

theorem fact6x935936x1043114 : directEndpoint [12,3,3,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-840 : ℤ) := by
  refine certified_endpoint [([10,3,3,1,1],-480),([12,2,2,1,1],45),([12,3,1,1,1],-235),([12,3,3],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x233984x260778,fact6x239616x260778,fact6x247808x260778,fact6x149504x260778,by simp⟩

theorem fact6x598016x1043114 : directEndpoint [14,3,3] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (96 : ℤ) := by
  refine certified_endpoint [([12,3,3],80),([14,2,2],29),([14,3,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x149504x260778,fact6x172032x260778,fact6x204800x260778,by simp⟩

theorem fact6x3743744x4172458 : directEndpoint [14,3,3,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1312 : ℤ) := by
  refine certified_endpoint [([12,3,3,1,1],-840),([14,2,2,1,1],56),([14,3,1,1,1],-320),([14,3,3],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x935936x1043114,fact6x958464x1043114,fact6x991232x1043114,fact6x598016x1043114,by simp⟩

theorem fact6x2392064x4172458 : directEndpoint [16,3,3] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (105 : ℤ) := by
  refine certified_endpoint [([14,3,3],96),([16,2,2],40),([16,3,1],49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x598016x1043114,fact6x688128x1043114,fact6x819200x1043114,by simp⟩

theorem fact6x14974976x16689834 : directEndpoint [16,3,3,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1890 : ℤ) := by
  refine certified_endpoint [([14,3,3,1,1],-1312),([16,2,2,1,1],60),([16,3,1,1,1],-413),([16,3,3],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3743744x4172458,fact6x3833856x4172458,fact6x3964928x4172458,fact6x2392064x4172458,by simp⟩

theorem fact6x9568256x16689834 : directEndpoint [18,3,3] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (104 : ℤ) := by
  refine certified_endpoint [([16,3,3],105),([18,2,2],53),([18,3,1],52)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x2392064x4172458,fact6x2752512x4172458,fact6x3276800x4172458,by simp⟩

theorem fact6x59899904x66759338 : directEndpoint [18,3,3,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-2560 : ℤ) := by
  refine certified_endpoint [([16,3,3,1,1],-1890),([18,2,2,1,1],54),([18,3,1,1,1],-512),([18,3,3],104)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14974976x16689834,fact6x15335424x16689834,fact6x15859712x16689834,fact6x9568256x16689834,by simp⟩

theorem fact6x14624x15018 : directEndpoint [6,3,3,1,1] [2,2,2,2,2,2,1,1] = (80 : ℤ) := by
  decide +kernel

theorem fact6x9344x15018 : directEndpoint [8,3,3] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem fact6x58496x60074 : directEndpoint [8,3,3,1,1] [2,2,2,2,2,2,2,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1],80),([8,2,2,1,1],-50),([8,3,1,1,1],35),([8,3,3],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14624x15018,fact6x14976x15018,fact6x15488x15018,fact6x9344x15018,by simp⟩

theorem fact6x37376x60074 : directEndpoint [10,3,3] [2,2,2,2,2,2,2,1,1] = (-84 : ℤ) := by
  decide +kernel

theorem fact6x233984x240298 : directEndpoint [10,3,3,1,1] [2,2,2,2,2,2,2,2,1,1] = (448 : ℤ) := by
  refine certified_endpoint [([8,3,3,1,1],210),([10,2,2,1,1],-90),([10,3,1,1,1],64),([10,3,3],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x58496x60074,fact6x59904x60074,fact6x61952x60074,fact6x37376x60074,by simp⟩

theorem fact6x149504x240298 : directEndpoint [12,3,3] [2,2,2,2,2,2,2,2,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([10,3,3],-84),([12,2,2],36),([12,3,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x37376x60074,fact6x43008x60074,fact6x51200x60074,by simp⟩

theorem fact6x935936x961194 : directEndpoint [12,3,3,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (840 : ℤ) := by
  refine certified_endpoint [([10,3,3,1,1],448),([12,2,2,1,1],-147),([12,3,1,1,1],105),([12,3,3],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x233984x240298,fact6x239616x240298,fact6x247808x240298,fact6x149504x240298,by simp⟩

theorem fact6x598016x961194 : directEndpoint [14,3,3] [2,2,2,2,2,2,2,2,2,1,1] = (-216 : ℤ) := by
  refine certified_endpoint [([12,3,3],-140),([14,2,2],49),([14,3,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x149504x240298,fact6x172032x240298,fact6x204800x240298,by simp⟩

theorem fact6x3743744x3844778 : directEndpoint [14,3,3,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (1440 : ℤ) := by
  refine certified_endpoint [([12,3,3,1,1],840),([14,2,2,1,1],-224),([14,3,1,1,1],160),([14,3,3],-216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x935936x961194,fact6x958464x961194,fact6x991232x961194,fact6x598016x961194,by simp⟩

theorem fact6x2392064x3844778 : directEndpoint [16,3,3] [2,2,2,2,2,2,2,2,2,2,1,1] = (-315 : ℤ) := by
  refine certified_endpoint [([14,3,3],-216),([16,2,2],64),([16,3,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x598016x961194,fact6x688128x961194,fact6x819200x961194,by simp⟩

theorem fact6x14974976x15379114 : directEndpoint [16,3,3,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (2310 : ℤ) := by
  refine certified_endpoint [([14,3,3,1,1],1440),([16,2,2,1,1],-324),([16,3,1,1,1],231),([16,3,3],-315)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3743744x3844778,fact6x3833856x3844778,fact6x3964928x3844778,fact6x2392064x3844778,by simp⟩

theorem fact6x9568256x15379114 : directEndpoint [18,3,3] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-440 : ℤ) := by
  refine certified_endpoint [([16,3,3],-315),([18,2,2],81),([18,3,1],-44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x2392064x3844778,fact6x2752512x3844778,fact6x3276800x3844778,by simp⟩

theorem fact6x59899904x61516458 : directEndpoint [18,3,3,1,1] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (3520 : ℤ) := by
  refine certified_endpoint [([16,3,3,1,1],2310),([18,2,2,1,1],-450),([18,3,1,1,1],320),([18,3,3],-440)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14974976x15379114,fact6x15335424x15379114,fact6x15859712x15379114,fact6x9568256x15379114,by simp⟩

theorem fact6x14624x16362 : directEndpoint [6,3,3,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (-16 : ℤ) := by
  decide +kernel

theorem fact6x9344x16362 : directEndpoint [8,3,3] [2,2,2,1,1,1,1,1,1,1,1] = (105 : ℤ) := by
  decide +kernel

theorem fact6x58496x65450 : directEndpoint [8,3,3,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1],-16),([8,2,2,1,1],-182),([8,3,1,1,1],-229),([8,3,3],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14624x16362,fact6x14976x16362,fact6x15488x16362,fact6x9344x16362,by simp⟩

theorem fact6x37376x65450 : directEndpoint [10,3,3] [2,2,2,2,1,1,1,1,1,1,1,1] = (176 : ℤ) := by
  decide +kernel

theorem fact6x233984x261802 : directEndpoint [10,3,3,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-512 : ℤ) := by
  refine certified_endpoint [([8,3,3,1,1],-168),([10,2,2,1,1],-216),([10,3,1,1,1],-384),([10,3,3],176)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x58496x65450,fact6x59904x65450,fact6x61952x65450,fact6x37376x65450,by simp⟩

theorem fact6x149504x261802 : directEndpoint [12,3,3] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (260 : ℤ) := by
  refine certified_endpoint [([10,3,3],176),([12,2,2],64),([12,3,1],148)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x37376x65450,fact6x43008x65450,fact6x51200x65450,by simp⟩

theorem fact6x935936x1047210 : directEndpoint [12,3,3,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1110 : ℤ) := by
  refine certified_endpoint [([10,3,3,1,1],-512),([12,2,2,1,1],-237),([12,3,1,1,1],-575),([12,3,3],260)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x233984x261802,fact6x239616x261802,fact6x247808x261802,fact6x149504x261802,by simp⟩

theorem fact6x598016x1047210 : directEndpoint [14,3,3] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (354 : ℤ) := by
  refine certified_endpoint [([12,3,3],260),([14,2,2],71),([14,3,1],165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x149504x261802,fact6x172032x261802,fact6x204800x261802,by simp⟩

theorem fact6x3743744x4188842 : directEndpoint [14,3,3,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-2016 : ℤ) := by
  refine certified_endpoint [([12,3,3,1,1],-1110),([14,2,2,1,1],-248),([14,3,1,1,1],-800),([14,3,3],354)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x935936x1047210,fact6x958464x1047210,fact6x991232x1047210,fact6x598016x1047210,by simp⟩

theorem fact6x2392064x4188842 : directEndpoint [16,3,3] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (455 : ℤ) := by
  refine certified_endpoint [([14,3,3],354),([16,2,2],80),([16,3,1],181)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x598016x1047210,fact6x688128x1047210,fact6x819200x1047210,by simp⟩

theorem fact6x14974976x16755370 : directEndpoint [16,3,3,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-3276 : ℤ) := by
  refine certified_endpoint [([14,3,3,1,1],-2016),([16,2,2,1,1],-252),([16,3,1,1,1],-1057),([16,3,3],455)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3743744x4188842,fact6x3833856x4188842,fact6x3964928x4188842,fact6x2392064x4188842,by simp⟩

theorem fact6x9568256x16755370 : directEndpoint [18,3,3] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([16,3,3],455),([18,2,2],91),([18,3,1],196)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x2392064x4188842,fact6x2752512x4188842,fact6x3276800x4188842,by simp⟩

theorem fact6x59899904x67021482 : directEndpoint [18,3,3,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-4928 : ℤ) := by
  refine certified_endpoint [([16,3,3,1,1],-3276),([18,2,2,1,1],-252),([18,3,1,1,1],-1344),([18,3,3],560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14974976x16755370,fact6x15335424x16755370,fact6x15859712x16755370,fact6x9568256x16755370,by simp⟩

theorem fact6x14624x16378 : directEndpoint [6,3,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-432 : ℤ) := by
  decide +kernel

theorem fact6x14976x16378 : directEndpoint [8,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (-98 : ℤ) := by
  decide +kernel

theorem fact6x9344x16378 : directEndpoint [8,3,3] [2,2,1,1,1,1,1,1,1,1,1,1] = (427 : ℤ) := by
  decide +kernel

theorem fact6x58496x65514 : directEndpoint [8,3,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-686 : ℤ) := by
  refine certified_endpoint [([6,3,3,1,1],-432),([8,2,2,1,1],-98),([8,3,1,1,1],75),([8,3,3],427)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14624x16378,fact6x14976x16378,fact6x15488x16378,fact6x9344x16378,by simp⟩

theorem fact6x10752x16378 : directEndpoint [10,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (225 : ℤ) := by
  decide +kernel

theorem fact6x59904x65514 : directEndpoint [10,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (-378 : ℤ) := by
  refine certified_endpoint [([8,2,2,1,1],-98),([10,1,1,1,1],55),([10,2,2],225)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14976x16378,fact6x15872x16378,fact6x10752x16378,by simp⟩

theorem fact6x37376x65514 : directEndpoint [10,3,3] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (588 : ℤ) := by
  decide +kernel

theorem fact6x233984x262058 : directEndpoint [10,3,3,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1152 : ℤ) := by
  refine certified_endpoint [([8,3,3,1,1],-686),([10,2,2,1,1],-378),([10,3,1,1,1],-256),([10,3,3],588)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x58496x65514,fact6x59904x65514,fact6x61952x65514,fact6x37376x65514,by simp⟩

theorem fact6x43008x65514 : directEndpoint [12,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (228 : ℤ) := by
  decide +kernel

theorem fact6x239616x262058 : directEndpoint [12,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-627 : ℤ) := by
  refine certified_endpoint [([10,2,2,1,1],-378),([12,1,1,1,1],21),([12,2,2],228)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x59904x65514,fact6x63488x65514,fact6x43008x65514,by simp⟩

theorem fact6x149504x262058 : directEndpoint [12,3,3] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (780 : ℤ) := by
  refine certified_endpoint [([10,3,3],588),([12,2,2],228),([12,3,1],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x37376x65514,fact6x43008x65514,fact6x51200x65514,by simp⟩

theorem fact6x935936x1048234 : directEndpoint [12,3,3,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1960 : ℤ) := by
  refine certified_endpoint [([10,3,3,1,1],-1152),([12,2,2,1,1],-627),([12,3,1,1,1],-655),([12,3,3],780)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x233984x262058,fact6x239616x262058,fact6x247808x262058,fact6x149504x262058,by simp⟩

theorem fact6x172032x262058 : directEndpoint [14,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (233 : ℤ) := by
  decide +kernel

theorem fact6x958464x1048234 : directEndpoint [14,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-848 : ℤ) := by
  refine certified_endpoint [([12,2,2,1,1],-627),([14,1,1,1,1],-12),([14,2,2],233)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x239616x262058,fact6x253952x262058,fact6x172032x262058,by simp⟩

theorem fact6x598016x1048234 : directEndpoint [14,3,3] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1000 : ℤ) := by
  refine certified_endpoint [([12,3,3],780),([14,2,2],233),([14,3,1],453)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x149504x262058,fact6x172032x262058,fact6x204800x262058,by simp⟩

theorem fact6x3743744x4192938 : directEndpoint [14,3,3,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-3232 : ℤ) := by
  refine certified_endpoint [([12,3,3,1,1],-1960),([14,2,2,1,1],-848),([14,3,1,1,1],-1120),([14,3,3],1000)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x935936x1048234,fact6x958464x1048234,fact6x991232x1048234,fact6x598016x1048234,by simp⟩

theorem fact6x688128x1048234 : directEndpoint [16,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (240 : ℤ) := by
  decide +kernel

theorem fact6x3833856x4192938 : directEndpoint [16,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1044 : ℤ) := by
  refine certified_endpoint [([14,2,2,1,1],-848),([16,1,1,1,1],-44),([16,2,2],240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x958464x1048234,fact6x1015808x1048234,fact6x688128x1048234,by simp⟩

theorem fact6x2392064x4192938 : directEndpoint [16,3,3] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1245 : ℤ) := by
  refine certified_endpoint [([14,3,3],1000),([16,2,2],240),([16,3,1],485)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x598016x1048234,fact6x688128x1048234,fact6x819200x1048234,by simp⟩

theorem fact6x14974976x16771754 : directEndpoint [16,3,3,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-5082 : ℤ) := by
  refine certified_endpoint [([14,3,3,1,1],-3232),([16,2,2,1,1],-1044),([16,3,1,1,1],-1649),([16,3,3],1245)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3743744x4192938,fact6x3833856x4192938,fact6x3964928x4192938,fact6x2392064x4192938,by simp⟩

theorem fact6x655360x1048234 : directEndpoint [18,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (40 : ℤ) := by
  decide +kernel

theorem fact6x2752512x4192938 : directEndpoint [18,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (249 : ℤ) := by
  refine certified_endpoint [([16,2,2],240),([18,1,1],31),([18,2],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x688128x1048234,fact6x917504x1048234,fact6x655360x1048234,by simp⟩

theorem fact6x15335424x16771754 : directEndpoint [18,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-1218 : ℤ) := by
  refine certified_endpoint [([16,2,2,1,1],-1044),([18,1,1,1,1],-75),([18,2,2],249)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3833856x4192938,fact6x4063232x4192938,fact6x2752512x4192938,by simp⟩

theorem fact6x9568256x16771754 : directEndpoint [18,3,3] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1512 : ℤ) := by
  refine certified_endpoint [([16,3,3],1245),([18,2,2],249),([18,3,1],516)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x2392064x4192938,fact6x2752512x4192938,fact6x3276800x4192938,by simp⟩

theorem fact6x59899904x67087018 : directEndpoint [18,3,3,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (-7616 : ℤ) := by
  refine certified_endpoint [([16,3,3,1,1],-5082),([18,2,2,1,1],-1218),([18,3,1,1,1],-2240),([18,3,3],1512)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x14974976x16771754,fact6x15335424x16771754,fact6x15859712x16771754,fact6x9568256x16771754,by simp⟩

private theorem ready58 : reuseEndpoint [(([18,3,3,1,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),640),(([18,3,3,1,1],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),-2560),(([18,3,3,1,1],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),3520),(([18,3,3,1,1],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),-4928),(([18,3,3,1,1],[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]),-7616)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x59899904x65710762,fact6x59899904x66759338,fact6x59899904x61516458,fact6x59899904x67021482,fact6x59899904x67087018,by simp⟩

theorem fact6x13600x16042 : directEndpoint [6,3,2,2,1] [2,2,2,2,2,1,1,1,1] = (23 : ℤ) := by
  decide +kernel

theorem fact6x54400x64170 : directEndpoint [8,3,2,2,1] [2,2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1],23),([8,3,1,1,1],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x13600x16042,fact6x15488x16042,by simp⟩

theorem fact6x217600x256682 : directEndpoint [10,3,2,2,1] [2,2,2,2,2,2,2,1,1,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,1],48),([10,3,1,1,1],-32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x54400x64170,fact6x61952x64170,by simp⟩

theorem fact6x870400x1026730 : directEndpoint [12,3,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (115 : ℤ) := by
  refine certified_endpoint [([10,3,2,2,1],80),([12,3,1,1,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x217600x256682,fact6x247808x256682,by simp⟩

theorem fact6x3481600x4106922 : directEndpoint [14,3,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (147 : ℤ) := by
  refine certified_endpoint [([12,3,2,2,1],115),([14,3,1,1,1],-32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x870400x1026730,fact6x991232x1026730,by simp⟩

theorem fact6x13926400x16427690 : directEndpoint [16,3,2,2,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (168 : ℤ) := by
  refine certified_endpoint [([14,3,2,2,1],147),([16,3,1,1,1],-21)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3481600x4106922,fact6x3964928x4106922,by simp⟩

theorem fact6x55705600x65710762 : directEndpoint [18,3,2,2,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (168 : ℤ) := by
  refine certified_endpoint [([16,3,2,2,1],168),([18,3,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x13926400x16427690,fact6x15859712x16427690,by simp⟩

theorem fact6x13600x16298 : directEndpoint [6,3,2,2,1] [2,2,2,2,1,1,1,1,1,1] = (63 : ℤ) := by
  decide +kernel

theorem fact6x54400x65194 : directEndpoint [8,3,2,2,1] [2,2,2,2,2,1,1,1,1,1,1] = (160 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1],63),([8,3,1,1,1],-97)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x13600x16298,fact6x15488x16298,by simp⟩

theorem fact6x217600x260778 : directEndpoint [10,3,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (320 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,1],160),([10,3,1,1,1],-160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x54400x65194,fact6x61952x65194,by simp⟩

theorem fact6x870400x1043114 : directEndpoint [12,3,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (555 : ℤ) := by
  refine certified_endpoint [([10,3,2,2,1],320),([12,3,1,1,1],-235)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x217600x260778,fact6x247808x260778,by simp⟩

theorem fact6x3481600x4172458 : directEndpoint [14,3,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (875 : ℤ) := by
  refine certified_endpoint [([12,3,2,2,1],555),([14,3,1,1,1],-320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x870400x1043114,fact6x991232x1043114,by simp⟩

theorem fact6x13926400x16689834 : directEndpoint [16,3,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (1288 : ℤ) := by
  refine certified_endpoint [([14,3,2,2,1],875),([16,3,1,1,1],-413)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3481600x4172458,fact6x3964928x4172458,by simp⟩

theorem fact6x55705600x66759338 : directEndpoint [18,3,2,2,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (1800 : ℤ) := by
  refine certified_endpoint [([16,3,2,2,1],1288),([18,3,1,1,1],-512)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x13926400x16689834,fact6x15859712x16689834,by simp⟩

theorem fact6x13600x15018 : directEndpoint [6,3,2,2,1] [2,2,2,2,2,2,1,1] = (-21 : ℤ) := by
  decide +kernel

theorem fact6x54400x60074 : directEndpoint [8,3,2,2,1] [2,2,2,2,2,2,2,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1],-21),([8,3,1,1,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x13600x15018,fact6x15488x15018,by simp⟩

theorem fact6x217600x240298 : directEndpoint [10,3,2,2,1] [2,2,2,2,2,2,2,2,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,1],-56),([10,3,1,1,1],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x54400x60074,fact6x61952x60074,by simp⟩

theorem fact6x870400x961194 : directEndpoint [12,3,2,2,1] [2,2,2,2,2,2,2,2,2,1,1] = (-225 : ℤ) := by
  refine certified_endpoint [([10,3,2,2,1],-120),([12,3,1,1,1],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x217600x240298,fact6x247808x240298,by simp⟩

theorem fact6x3481600x3844778 : directEndpoint [14,3,2,2,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-385 : ℤ) := by
  refine certified_endpoint [([12,3,2,2,1],-225),([14,3,1,1,1],160)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x870400x961194,fact6x991232x961194,by simp⟩

theorem fact6x13926400x15379114 : directEndpoint [16,3,2,2,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-616 : ℤ) := by
  refine certified_endpoint [([14,3,2,2,1],-385),([16,3,1,1,1],231)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3481600x3844778,fact6x3964928x3844778,by simp⟩

theorem fact6x55705600x61516458 : directEndpoint [18,3,2,2,1] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (-936 : ℤ) := by
  refine certified_endpoint [([16,3,2,2,1],-616),([18,3,1,1,1],320)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x13926400x15379114,fact6x15859712x15379114,by simp⟩

theorem fact6x13600x16362 : directEndpoint [6,3,2,2,1] [2,2,2,1,1,1,1,1,1,1,1] = (147 : ℤ) := by
  decide +kernel

theorem fact6x54400x65450 : directEndpoint [8,3,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (376 : ℤ) := by
  refine certified_endpoint [([6,3,2,2,1],147),([8,3,1,1,1],-229)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x13600x16362,fact6x15488x16362,by simp⟩

theorem fact6x217600x261802 : directEndpoint [10,3,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (760 : ℤ) := by
  refine certified_endpoint [([8,3,2,2,1],376),([10,3,1,1,1],-384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x54400x65450,fact6x61952x65450,by simp⟩

theorem fact6x870400x1047210 : directEndpoint [12,3,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1335 : ℤ) := by
  refine certified_endpoint [([10,3,2,2,1],760),([12,3,1,1,1],-575)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x217600x261802,fact6x247808x261802,by simp⟩

theorem fact6x3481600x4188842 : directEndpoint [14,3,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (2135 : ℤ) := by
  refine certified_endpoint [([12,3,2,2,1],1335),([14,3,1,1,1],-800)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x870400x1047210,fact6x991232x1047210,by simp⟩

theorem fact6x13926400x16755370 : directEndpoint [16,3,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (3192 : ℤ) := by
  refine certified_endpoint [([14,3,2,2,1],2135),([16,3,1,1,1],-1057)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x3481600x4188842,fact6x3964928x4188842,by simp⟩

theorem fact6x55705600x67021482 : directEndpoint [18,3,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (4536 : ℤ) := by
  refine certified_endpoint [([16,3,2,2,1],3192),([18,3,1,1,1],-1344)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x13926400x16755370,fact6x15859712x16755370,by simp⟩

private theorem ready60 : reuseEndpoint [(([18,3,2,2,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),168),(([18,3,2,2,1],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),1800),(([18,3,2,2,1],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),-936),(([18,3,2,2,1],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),4536)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact6x55705600x65710762,fact6x55705600x66759338,fact6x55705600x61516458,fact6x55705600x67021482,by simp⟩
def rows52 : List (List ℕ) := [[5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src52 : rows52.all sourceCheck = true := by decide +kernel
theorem norm52 : (rows52.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos52 : (rows52.map (finiteEnergyTerm 26 X true)).sum = (136217108351717593200000000 : ℤ) := by decide +kernel
theorem neg52 : (rows52.map (finiteEnergyTerm 26 X false)).sum = (136217108351717593200000000 : ℤ) := by decide +kernel
theorem trg52 : rows52.all targetCheck = true := by decide +kernel

def rows53 : List (List ℕ) := [[5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src53 : rows53.all sourceCheck = true := by decide +kernel
theorem norm53 : (rows53.map (sourceTerm 26 X)).sum = (134427035890451304000000 : ℤ) := by decide +kernel
theorem pos53 : (rows53.map (finiteEnergyTerm 26 X true)).sum = (637676067527914048008201426600000000 : ℤ) := by decide +kernel
theorem neg53 : (rows53.map (finiteEnergyTerm 26 X false)).sum = (637331400102993864016479330600000000 : ℤ) := by decide +kernel
theorem trg53 : rows53.all targetCheck = true := by decide +kernel

def rows54 : List (List ℕ) := [[5,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]]
theorem src54 : rows54.all sourceCheck = true := by
  simp only [rows54,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass67106128,by decide +kernel⟩
theorem norm54 : (rows54.map (sourceTerm 26 X)).sum = (1086357603938477270400000 : ℤ) := by decide +kernel
theorem pos54 : (rows54.map (finiteEnergyTerm 26 X true)).sum = (36610405735232055365640041040000000 : ℤ) := by decide +kernel
theorem neg54 : (rows54.map (finiteEnergyTerm 26 X false)).sum = (33825013084031502044743471440000000 : ℤ) := by decide +kernel
theorem trg54 : rows54.all targetCheck = true := by
  unfold targetCheck
  rw [←ready54]
  decide +kernel

def rows55 : List (List ℕ) := [[5,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,2,2,1,1,1,1,1,1,1],[5,2,2,2,2,2,2,2,2,1,1,1,1,1],[5,2,2,2,2,2,2,2,2,2,1,1,1],[5,2,2,2,2,2,2,2,2,2,2,1]]
theorem src55 : rows55.all sourceCheck = true := by
  simp only [rows55,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass67065168,by decide +kernel,pass66409808,by decide +kernel,pass55924048⟩
theorem norm55 : (rows55.map (sourceTerm 26 X)).sum = (2201384661358477795200000 : ℤ) := by decide +kernel
theorem pos55 : (rows55.map (finiteEnergyTerm 26 X true)).sum = (80596873284576822431505767520000000 : ℤ) := by decide +kernel
theorem neg55 : (rows55.map (finiteEnergyTerm 26 X false)).sum = (74952580248854880685035642720000000 : ℤ) := by decide +kernel
theorem trg55 : rows55.all targetCheck = true := by
  unfold targetCheck
  rw [←ready55]
  decide +kernel

def rows56 : List (List ℕ) := [[5,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src56 : rows56.all sourceCheck = true := by decide +kernel
theorem norm56 : (rows56.map (sourceTerm 26 X)).sum = (3901671560378592000000 : ℤ) := by decide +kernel
theorem pos56 : (rows56.map (finiteEnergyTerm 26 X true)).sum = (3625063092759794411890356192000000 : ℤ) := by decide +kernel
theorem neg56 : (rows56.map (finiteEnergyTerm 26 X false)).sum = (3625048049474926216191040992000000 : ℤ) := by decide +kernel
theorem trg56 : rows56.all targetCheck = true := by decide +kernel

def rows57 : List (List ℕ) := [[5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,2,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,2,2,1,1,1,1,1,1],[5,3,2,2,2,2,2,2,2,1,1,1,1]]
theorem src57 : rows57.all sourceCheck = true := by
  simp only [rows57,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,pass67086992,by decide +kernel,pass66759312,by decide +kernel⟩
theorem norm57 : (rows57.map (sourceTerm 26 X)).sum = (2298183882002187379200000 : ℤ) := by decide +kernel
theorem pos57 : (rows57.map (finiteEnergyTerm 26 X true)).sum = (22735275716197865086610119776000000 : ℤ) := by decide +kernel
theorem neg57 : (rows57.map (finiteEnergyTerm 26 X false)).sum = (22726414838422417452950876256000000 : ℤ) := by decide +kernel
theorem trg57 : rows57.all targetCheck = true := by
  unfold targetCheck
  rw [←ready57]
  decide +kernel

def rows58 : List (List ℕ) := [[5,3,2,2,2,2,2,2,2,2,1,1],[5,3,2,2,2,2,2,2,2,2,2],[5,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,2,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,2,2,1,1,1,1,1,1,1],[5,3,3,2,2,2,2,2,1,1,1,1,1],[5,3,3,2,2,2,2,2,2,1,1,1],[5,3,3,2,2,2,2,2,2,2,1],[5,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,3,2,1,1,1,1,1,1,1,1,1,1],[5,3,3,3,2,2,1,1,1,1,1,1,1,1],[5,3,3,3,2,2,2,1,1,1,1,1,1],[5,3,3,3,2,2,2,2,1,1,1,1],[5,3,3,3,2,2,2,2,2,1,1]]
theorem src58 : rows58.all sourceCheck = true := by
  simp only [rows58,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass61516432,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass66933904,by decide +kernel,pass64312464,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm58 : (rows58.map (sourceTerm 26 X)).sum = (3090900129952511036160000 : ℤ) := by decide +kernel
theorem pos58 : (rows58.map (finiteEnergyTerm 26 X true)).sum = (720341152997367781846325399040000 : ℤ) := by decide +kernel
theorem neg58 : (rows58.map (finiteEnergyTerm 26 X false)).sum = (717444626334402140720207101440000 : ℤ) := by decide +kernel
theorem trg58 : rows58.all targetCheck = true := by
  unfold targetCheck
  rw [←ready58]
  decide +kernel

def rows59 : List (List ℕ) := [[5,3,3,3,2,2,2,2,2,2],[5,3,3,3,3,1,1,1,1,1,1,1,1,1],[5,3,3,3,3,2,1,1,1,1,1,1,1],[5,3,3,3,3,2,2,1,1,1,1,1],[5,3,3,3,3,2,2,2,1,1,1],[5,3,3,3,3,2,2,2,2,1],[5,3,3,3,3,3,1,1,1,1,1,1],[5,3,3,3,3,3,2,1,1,1,1],[5,3,3,3,3,3,2,2,1,1],[5,3,3,3,3,3,2,2,2],[5,3,3,3,3,3,3,1,1,1],[5,3,3,3,3,3,3,2,1],[5,3,3,3,3,3,3,3],[5,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src59 : rows59.all sourceCheck = true := by decide +kernel
theorem norm59 : (rows59.map (sourceTerm 26 X)).sum = (2987288588335702210560000 : ℤ) := by decide +kernel
theorem pos59 : (rows59.map (finiteEnergyTerm 26 X true)).sum = (431419668522130237454144640000 : ℤ) := by decide +kernel
theorem neg59 : (rows59.map (finiteEnergyTerm 26 X false)).sum = (360581175296302294719665280000 : ℤ) := by decide +kernel
theorem trg59 : rows59.all targetCheck = true := by decide +kernel

def rows60 : List (List ℕ) := [[5,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,2,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,2,2,1,1,1,1,1,1,1],[5,4,2,2,2,2,2,2,1,1,1,1,1],[5,4,2,2,2,2,2,2,2,1,1,1],[5,4,2,2,2,2,2,2,2,2,1],[5,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,3,2,2,1,1,1,1,1,1,1,1,1,1],[5,4,3,2,2,2,1,1,1,1,1,1,1,1],[5,4,3,2,2,2,2,1,1,1,1,1,1],[5,4,3,2,2,2,2,2,1,1,1,1],[5,4,3,2,2,2,2,2,2,1,1],[5,4,3,2,2,2,2,2,2,2]]
theorem src60 : rows60.all sourceCheck = true := by
  simp only [rows60,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,pass67097872,by decide +kernel,pass66934032,by decide +kernel,pass64312592,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm60 : (rows60.map (sourceTerm 26 X)).sum = (3194744727531307991040000 : ℤ) := by decide +kernel
theorem pos60 : (rows60.map (finiteEnergyTerm 26 X true)).sum = (222260726951484819205371603840000 : ℤ) := by decide +kernel
theorem neg60 : (rows60.map (finiteEnergyTerm 26 X false)).sum = (235533717559098982189663136640000 : ℤ) := by decide +kernel
theorem trg60 : rows60.all targetCheck = true := by
  unfold targetCheck
  rw [←ready60]
  decide +kernel

def rows61 : List (List ℕ) := [[5,4,3,3,1,1,1,1,1,1,1,1,1,1,1],[5,4,3,3,2,1,1,1,1,1,1,1,1,1],[5,4,3,3,2,2,1,1,1,1,1,1,1],[5,4,3,3,2,2,2,1,1,1,1,1],[5,4,3,3,2,2,2,2,1,1,1],[5,4,3,3,2,2,2,2,2,1],[5,4,3,3,3,1,1,1,1,1,1,1,1],[5,4,3,3,3,2,1,1,1,1,1,1],[5,4,3,3,3,2,2,1,1,1,1],[5,4,3,3,3,2,2,2,1,1],[5,4,3,3,3,2,2,2,2],[5,4,3,3,3,3,1,1,1,1,1],[5,4,3,3,3,3,2,1,1,1],[5,4,3,3,3,3,2,2,1],[5,4,3,3,3,3,3,1,1],[5,4,3,3,3,3,3,2]]
theorem src61 : rows61.all sourceCheck = true := by decide +kernel
theorem norm61 : (rows61.map (sourceTerm 26 X)).sum = (3127598186459693506560000 : ℤ) := by decide +kernel
theorem pos61 : (rows61.map (finiteEnergyTerm 26 X true)).sum = (14397302894125891951411200000 : ℤ) := by decide +kernel
theorem neg61 : (rows61.map (finiteEnergyTerm 26 X false)).sum = (13842174331702373932154880000 : ℤ) := by decide +kernel
theorem trg61 : rows61.all targetCheck = true := by decide +kernel


#print axioms trg61
end
end KiwiLean.S0047.FiniteAtlas26
