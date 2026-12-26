import KiwiLean.S0047.FiniteAtlas26Tree12
import KiwiLean.S0047.FiniteEndpointFacts
import KiwiLean.S0047.FiniteAtlas26Data
namespace KiwiLean.S0047.FiniteAtlas26
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


theorem fact5x10784x16042 : directEndpoint [6,4,2,2] [2,2,2,2,2,1,1,1,1] = (70 : ℤ) := by
  decide +kernel

theorem fact5x10880x16042 : directEndpoint [8,2,2,2] [2,2,2,2,2,1,1,1,1] = (44 : ℤ) := by
  decide +kernel

theorem fact5x14464x16042 : directEndpoint [8,4,1,1] [2,2,2,2,2,1,1,1,1] = (-50 : ℤ) := by
  decide +kernel

theorem fact5x10368x16042 : directEndpoint [8,4,2] [2,2,2,2,2,1,1,1,1] = (28 : ℤ) := by
  decide +kernel

theorem fact5x43136x64170 : directEndpoint [8,4,2,2] [2,2,2,2,2,2,1,1,1,1] = (192 : ℤ) := by
  refine certified_endpoint [([6,4,2,2],70),([8,2,2,2],44),([8,4,1,1],-50),([8,4,2],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10784x16042,fact5x10880x16042,fact5x14464x16042,fact5x10368x16042,by simp⟩

theorem fact5x43520x64170 : directEndpoint [10,2,2,2] [2,2,2,2,2,2,1,1,1,1] = (80 : ℤ) := by
  decide +kernel

theorem fact5x57856x64170 : directEndpoint [10,4,1,1] [2,2,2,2,2,2,1,1,1,1] = (-88 : ℤ) := by
  decide +kernel

theorem fact5x41472x64170 : directEndpoint [10,4,2] [2,2,2,2,2,2,1,1,1,1] = (60 : ℤ) := by
  decide +kernel

theorem fact5x172544x256682 : directEndpoint [10,4,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([8,4,2,2],192),([10,2,2,2],80),([10,4,1,1],-88),([10,4,2],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x43136x64170,fact5x43520x64170,fact5x57856x64170,fact5x41472x64170,by simp⟩

theorem fact5x59392x64170 : directEndpoint [12,2,1,1] [2,2,2,2,2,2,1,1,1,1] = (-28 : ℤ) := by
  decide +kernel

theorem fact5x43008x64170 : directEndpoint [12,2,2] [2,2,2,2,2,2,1,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem fact5x174080x256682 : directEndpoint [12,2,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (132 : ℤ) := by
  refine certified_endpoint [([10,2,2,2],80),([12,2,1,1],-28),([12,2,2],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x43520x64170,fact5x59392x64170,fact5x43008x64170,by simp⟩

theorem fact5x34816x64170 : directEndpoint [12,4] [2,2,2,2,2,2,1,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem fact5x231424x256682 : directEndpoint [12,4,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([10,4,1,1],-88),([12,2,1,1],-28),([12,4],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x57856x64170,fact5x59392x64170,fact5x34816x64170,by simp⟩

theorem fact5x165888x256682 : directEndpoint [12,4,2] [2,2,2,2,2,2,2,1,1,1,1] = (108 : ℤ) := by
  refine certified_endpoint [([10,4,2],60),([12,2,2],24),([12,4],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x41472x64170,fact5x43008x64170,fact5x34816x64170,by simp⟩

theorem fact5x690176x1026730 : directEndpoint [12,4,2,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (800 : ℤ) := by
  refine certified_endpoint [([10,4,2,2],420),([12,2,2,2],132),([12,4,1,1],-140),([12,4,2],108)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x172544x256682,fact5x174080x256682,fact5x231424x256682,fact5x165888x256682,by simp⟩

theorem fact5x237568x256682 : directEndpoint [14,2,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-36 : ℤ) := by
  decide +kernel

theorem fact5x172032x256682 : directEndpoint [14,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (35 : ℤ) := by
  decide +kernel

theorem fact5x696320x1026730 : directEndpoint [14,2,2,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (203 : ℤ) := by
  refine certified_endpoint [([12,2,2,2],132),([14,2,1,1],-36),([14,2,2],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x174080x256682,fact5x237568x256682,fact5x172032x256682,by simp⟩

theorem fact5x139264x256682 : directEndpoint [14,4] [2,2,2,2,2,2,2,1,1,1,1] = (32 : ℤ) := by
  decide +kernel

theorem fact5x925696x1026730 : directEndpoint [14,4,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-208 : ℤ) := by
  refine certified_endpoint [([12,4,1,1],-140),([14,2,1,1],-36),([14,4],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x231424x256682,fact5x237568x256682,fact5x139264x256682,by simp⟩

theorem fact5x663552x1026730 : directEndpoint [14,4,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (175 : ℤ) := by
  refine certified_endpoint [([12,4,2],108),([14,2,2],35),([14,4],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x165888x256682,fact5x172032x256682,fact5x139264x256682,by simp⟩

theorem fact5x2760704x4106922 : directEndpoint [14,4,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (1386 : ℤ) := by
  refine certified_endpoint [([12,4,2,2],800),([14,2,2,2],203),([14,4,1,1],-208),([14,4,2],175)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x690176x1026730,fact5x696320x1026730,fact5x925696x1026730,fact5x663552x1026730,by simp⟩

theorem fact5x950272x1026730 : directEndpoint [16,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem fact5x688128x1026730 : directEndpoint [16,2,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  decide +kernel

theorem fact5x2785280x4106922 : directEndpoint [16,2,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (296 : ℤ) := by
  refine certified_endpoint [([14,2,2,2],203),([16,2,1,1],-45),([16,2,2],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x696320x1026730,fact5x950272x1026730,fact5x688128x1026730,by simp⟩

theorem fact5x557056x1026730 : directEndpoint [16,4] [2,2,2,2,2,2,2,2,1,1,1,1] = (41 : ℤ) := by
  decide +kernel

theorem fact5x3702784x4106922 : directEndpoint [16,4,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-294 : ℤ) := by
  refine certified_endpoint [([14,4,1,1],-208),([16,2,1,1],-45),([16,4],41)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x925696x1026730,fact5x950272x1026730,fact5x557056x1026730,by simp⟩

theorem fact5x2654208x4106922 : directEndpoint [16,4,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (264 : ℤ) := by
  refine certified_endpoint [([14,4,2],175),([16,2,2],48),([16,4],41)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x663552x1026730,fact5x688128x1026730,fact5x557056x1026730,by simp⟩

theorem fact5x11042816x16427690 : directEndpoint [16,4,2,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (2240 : ℤ) := by
  refine certified_endpoint [([14,4,2,2],1386),([16,2,2,2],296),([16,4,1,1],-294),([16,4,2],264)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2760704x4106922,fact5x2785280x4106922,fact5x3702784x4106922,fact5x2654208x4106922,by simp⟩

theorem fact5x3801088x4106922 : directEndpoint [18,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-55 : ℤ) := by
  decide +kernel

theorem fact5x917504x1026730 : directEndpoint [18,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem fact5x655360x1026730 : directEndpoint [18,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem fact5x2752512x4106922 : directEndpoint [18,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (63 : ℤ) := by
  refine certified_endpoint [([16,2,2],48),([18,1,1],-5),([18,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x688128x1026730,fact5x917504x1026730,fact5x655360x1026730,by simp⟩

theorem fact5x11141120x16427690 : directEndpoint [18,2,2,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (414 : ℤ) := by
  refine certified_endpoint [([16,2,2,2],296),([18,2,1,1],-55),([18,2,2],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2785280x4106922,fact5x3801088x4106922,fact5x2752512x4106922,by simp⟩

theorem fact5x2228224x4106922 : directEndpoint [18,4] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (51 : ℤ) := by
  decide +kernel

theorem fact5x14811136x16427690 : directEndpoint [18,4,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-400 : ℤ) := by
  refine certified_endpoint [([16,4,1,1],-294),([18,2,1,1],-55),([18,4],51)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x3702784x4106922,fact5x3801088x4106922,fact5x2228224x4106922,by simp⟩

theorem fact5x10616832x16427690 : directEndpoint [18,4,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (378 : ℤ) := by
  refine certified_endpoint [([16,4,2],264),([18,2,2],63),([18,4],51)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2654208x4106922,fact5x2752512x4106922,fact5x2228224x4106922,by simp⟩

theorem fact5x44171264x65710762 : directEndpoint [18,4,2,2] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (3432 : ℤ) := by
  refine certified_endpoint [([16,4,2,2],2240),([18,2,2,2],414),([18,4,1,1],-400),([18,4,2],378)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x11042816x16427690,fact5x11141120x16427690,fact5x14811136x16427690,fact5x10616832x16427690,by simp⟩

theorem fact5x10784x16298 : directEndpoint [6,4,2,2] [2,2,2,2,1,1,1,1,1,1] = (66 : ℤ) := by
  decide +kernel

theorem fact5x10880x16298 : directEndpoint [8,2,2,2] [2,2,2,2,1,1,1,1,1,1] = (44 : ℤ) := by
  decide +kernel

theorem fact5x14464x16298 : directEndpoint [8,4,1,1] [2,2,2,2,1,1,1,1,1,1] = (-70 : ℤ) := by
  decide +kernel

theorem fact5x10368x16298 : directEndpoint [8,4,2] [2,2,2,2,1,1,1,1,1,1] = (60 : ℤ) := by
  decide +kernel

theorem fact5x43136x65194 : directEndpoint [8,4,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (240 : ℤ) := by
  refine certified_endpoint [([6,4,2,2],66),([8,2,2,2],44),([8,4,1,1],-70),([8,4,2],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10784x16298,fact5x10880x16298,fact5x14464x16298,fact5x10368x16298,by simp⟩

theorem fact5x43520x65194 : directEndpoint [10,2,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (90 : ℤ) := by
  decide +kernel

theorem fact5x57856x65194 : directEndpoint [10,4,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-140 : ℤ) := by
  decide +kernel

theorem fact5x41472x65194 : directEndpoint [10,4,2] [2,2,2,2,2,1,1,1,1,1,1] = (110 : ℤ) := by
  decide +kernel

theorem fact5x172544x260778 : directEndpoint [10,4,2,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (580 : ℤ) := by
  refine certified_endpoint [([8,4,2,2],240),([10,2,2,2],90),([10,4,1,1],-140),([10,4,2],110)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x43136x65194,fact5x43520x65194,fact5x57856x65194,fact5x41472x65194,by simp⟩

theorem fact5x59392x65194 : directEndpoint [12,2,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-46 : ℤ) := by
  decide +kernel

theorem fact5x43008x65194 : directEndpoint [12,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact5x174080x260778 : directEndpoint [12,2,2,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (156 : ℤ) := by
  refine certified_endpoint [([10,2,2,2],90),([12,2,1,1],-46),([12,2,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x43520x65194,fact5x59392x65194,fact5x43008x65194,by simp⟩

theorem fact5x34816x65194 : directEndpoint [12,4] [2,2,2,2,2,1,1,1,1,1,1] = (50 : ℤ) := by
  decide +kernel

theorem fact5x231424x260778 : directEndpoint [12,4,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-236 : ℤ) := by
  refine certified_endpoint [([10,4,1,1],-140),([12,2,1,1],-46),([12,4],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x57856x65194,fact5x59392x65194,fact5x34816x65194,by simp⟩

theorem fact5x165888x260778 : directEndpoint [12,4,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (180 : ℤ) := by
  refine certified_endpoint [([10,4,2],110),([12,2,2],20),([12,4],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x41472x65194,fact5x43008x65194,fact5x34816x65194,by simp⟩

theorem fact5x690176x1043114 : directEndpoint [12,4,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (1152 : ℤ) := by
  refine certified_endpoint [([10,4,2,2],580),([12,2,2,2],156),([12,4,1,1],-236),([12,4,2],180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x172544x260778,fact5x174080x260778,fact5x231424x260778,fact5x165888x260778,by simp⟩

theorem fact5x237568x260778 : directEndpoint [14,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-60 : ℤ) := by
  decide +kernel

theorem fact5x172032x260778 : directEndpoint [14,2,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (29 : ℤ) := by
  decide +kernel

theorem fact5x696320x1043114 : directEndpoint [14,2,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (245 : ℤ) := by
  refine certified_endpoint [([12,2,2,2],156),([14,2,1,1],-60),([14,2,2],29)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x174080x260778,fact5x237568x260778,fact5x172032x260778,by simp⟩

theorem fact5x139264x260778 : directEndpoint [14,4] [2,2,2,2,2,2,1,1,1,1,1,1] = (64 : ℤ) := by
  decide +kernel

theorem fact5x925696x1043114 : directEndpoint [14,4,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-360 : ℤ) := by
  refine certified_endpoint [([12,4,1,1],-236),([14,2,1,1],-60),([14,4],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x231424x260778,fact5x237568x260778,fact5x139264x260778,by simp⟩

theorem fact5x663552x1043114 : directEndpoint [14,4,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (273 : ℤ) := by
  refine certified_endpoint [([12,4,2],180),([14,2,2],29),([14,4],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x165888x260778,fact5x172032x260778,fact5x139264x260778,by simp⟩

theorem fact5x2760704x4172458 : directEndpoint [14,4,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (2030 : ℤ) := by
  refine certified_endpoint [([12,4,2,2],1152),([14,2,2,2],245),([14,4,1,1],-360),([14,4,2],273)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x690176x1043114,fact5x696320x1043114,fact5x925696x1043114,fact5x663552x1043114,by simp⟩

theorem fact5x950272x1043114 : directEndpoint [16,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-75 : ℤ) := by
  decide +kernel

theorem fact5x688128x1043114 : directEndpoint [16,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (40 : ℤ) := by
  decide +kernel

theorem fact5x2785280x4172458 : directEndpoint [16,2,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (360 : ℤ) := by
  refine certified_endpoint [([14,2,2,2],245),([16,2,1,1],-75),([16,2,2],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x696320x1043114,fact5x950272x1043114,fact5x688128x1043114,by simp⟩

theorem fact5x557056x1043114 : directEndpoint [16,4] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (79 : ℤ) := by
  decide +kernel

theorem fact5x3702784x4172458 : directEndpoint [16,4,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-514 : ℤ) := by
  refine certified_endpoint [([14,4,1,1],-360),([16,2,1,1],-75),([16,4],79)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x925696x1043114,fact5x950272x1043114,fact5x557056x1043114,by simp⟩

theorem fact5x2654208x4172458 : directEndpoint [16,4,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (392 : ℤ) := by
  refine certified_endpoint [([14,4,2],273),([16,2,2],40),([16,4],79)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x663552x1043114,fact5x688128x1043114,fact5x557056x1043114,by simp⟩

theorem fact5x11042816x16689834 : directEndpoint [16,4,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (3296 : ℤ) := by
  refine certified_endpoint [([14,4,2,2],2030),([16,2,2,2],360),([16,4,1,1],-514),([16,4,2],392)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2760704x4172458,fact5x2785280x4172458,fact5x3702784x4172458,fact5x2654208x4172458,by simp⟩

theorem fact5x3801088x4172458 : directEndpoint [18,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-91 : ℤ) := by
  decide +kernel

theorem fact5x917504x1043114 : directEndpoint [18,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (3 : ℤ) := by
  decide +kernel

theorem fact5x655360x1043114 : directEndpoint [18,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem fact5x2752512x4172458 : directEndpoint [18,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (53 : ℤ) := by
  refine certified_endpoint [([16,2,2],40),([18,1,1],3),([18,2],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x688128x1043114,fact5x917504x1043114,fact5x655360x1043114,by simp⟩

theorem fact5x11141120x16689834 : directEndpoint [18,2,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (504 : ℤ) := by
  refine certified_endpoint [([16,2,2,2],360),([18,2,1,1],-91),([18,2,2],53)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2785280x4172458,fact5x3801088x4172458,fact5x2752512x4172458,by simp⟩

theorem fact5x2228224x4172458 : directEndpoint [18,4] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (95 : ℤ) := by
  decide +kernel

theorem fact5x14811136x16689834 : directEndpoint [18,4,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-700 : ℤ) := by
  refine certified_endpoint [([16,4,1,1],-514),([18,2,1,1],-91),([18,4],95)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x3702784x4172458,fact5x3801088x4172458,fact5x2228224x4172458,by simp⟩

theorem fact5x10616832x16689834 : directEndpoint [18,4,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (540 : ℤ) := by
  refine certified_endpoint [([16,4,2],392),([18,2,2],53),([18,4],95)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2654208x4172458,fact5x2752512x4172458,fact5x2228224x4172458,by simp⟩

theorem fact5x44171264x66759338 : directEndpoint [18,4,2,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (5040 : ℤ) := by
  refine certified_endpoint [([16,4,2,2],3296),([18,2,2,2],504),([18,4,1,1],-700),([18,4,2],540)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x11042816x16689834,fact5x11141120x16689834,fact5x14811136x16689834,fact5x10616832x16689834,by simp⟩

theorem fact5x10784x15018 : directEndpoint [6,4,2,2] [2,2,2,2,2,2,1,1] = (30 : ℤ) := by
  decide +kernel

theorem fact5x10880x15018 : directEndpoint [8,2,2,2] [2,2,2,2,2,2,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact5x14464x15018 : directEndpoint [8,4,1,1] [2,2,2,2,2,2,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem fact5x10368x15018 : directEndpoint [8,4,2] [2,2,2,2,2,2,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact5x43136x60074 : directEndpoint [8,4,2,2] [2,2,2,2,2,2,2,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([6,4,2,2],30),([8,2,2,2],36),([8,4,1,1],-10),([8,4,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10784x15018,fact5x10880x15018,fact5x14464x15018,fact5x10368x15018,by simp⟩

theorem fact5x43520x60074 : directEndpoint [10,2,2,2] [2,2,2,2,2,2,2,1,1] = (70 : ℤ) := by
  decide +kernel

theorem fact5x57856x60074 : directEndpoint [10,4,1,1] [2,2,2,2,2,2,2,1,1] = (-28 : ℤ) := by
  decide +kernel

theorem fact5x41472x60074 : directEndpoint [10,4,2] [2,2,2,2,2,2,2,1,1] = (70 : ℤ) := by
  decide +kernel

theorem fact5x172544x240298 : directEndpoint [10,4,2,2] [2,2,2,2,2,2,2,2,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([8,4,2,2],112),([10,2,2,2],70),([10,4,1,1],-28),([10,4,2],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x43136x60074,fact5x43520x60074,fact5x57856x60074,fact5x41472x60074,by simp⟩

theorem fact5x59392x60074 : directEndpoint [12,2,1,1] [2,2,2,2,2,2,2,1,1] = (-14 : ℤ) := by
  decide +kernel

theorem fact5x43008x60074 : directEndpoint [12,2,2] [2,2,2,2,2,2,2,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact5x174080x240298 : directEndpoint [12,2,2,2] [2,2,2,2,2,2,2,2,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([10,2,2,2],70),([12,2,1,1],-14),([12,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x43520x60074,fact5x59392x60074,fact5x43008x60074,by simp⟩

theorem fact5x34816x60074 : directEndpoint [12,4] [2,2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact5x231424x240298 : directEndpoint [12,4,1,1] [2,2,2,2,2,2,2,2,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([10,4,1,1],-28),([12,2,1,1],-14),([12,4],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x57856x60074,fact5x59392x60074,fact5x34816x60074,by simp⟩

theorem fact5x165888x240298 : directEndpoint [12,4,2] [2,2,2,2,2,2,2,2,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([10,4,2],70),([12,2,2],36),([12,4],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x41472x60074,fact5x43008x60074,fact5x34816x60074,by simp⟩

theorem fact5x690176x961194 : directEndpoint [12,4,2,2] [2,2,2,2,2,2,2,2,2,1,1] = (576 : ℤ) := by
  refine certified_endpoint [([10,4,2,2],280),([12,2,2,2],120),([12,4,1,1],-56),([12,4,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x172544x240298,fact5x174080x240298,fact5x231424x240298,fact5x165888x240298,by simp⟩

theorem fact5x237568x240298 : directEndpoint [14,2,1,1] [2,2,2,2,2,2,2,2,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact5x172032x240298 : directEndpoint [14,2,2] [2,2,2,2,2,2,2,2,1,1] = (49 : ℤ) := by
  decide +kernel

theorem fact5x696320x961194 : directEndpoint [14,2,2,2] [2,2,2,2,2,2,2,2,2,1,1] = (189 : ℤ) := by
  refine certified_endpoint [([12,2,2,2],120),([14,2,1,1],-20),([14,2,2],49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x174080x240298,fact5x237568x240298,fact5x172032x240298,by simp⟩

theorem fact5x139264x240298 : directEndpoint [14,4] [2,2,2,2,2,2,2,2,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact5x925696x961194 : directEndpoint [14,4,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-96 : ℤ) := by
  refine certified_endpoint [([12,4,1,1],-56),([14,2,1,1],-20),([14,4],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x231424x240298,fact5x237568x240298,fact5x139264x240298,by simp⟩

theorem fact5x663552x961194 : directEndpoint [14,4,2] [2,2,2,2,2,2,2,2,2,1,1] = (189 : ℤ) := by
  refine certified_endpoint [([12,4,2],120),([14,2,2],49),([14,4],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x165888x240298,fact5x172032x240298,fact5x139264x240298,by simp⟩

theorem fact5x2760704x3844778 : directEndpoint [14,4,2,2] [2,2,2,2,2,2,2,2,2,2,1,1] = (1050 : ℤ) := by
  refine certified_endpoint [([12,4,2,2],576),([14,2,2,2],189),([14,4,1,1],-96),([14,4,2],189)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x690176x961194,fact5x696320x961194,fact5x925696x961194,fact5x663552x961194,by simp⟩

theorem fact5x950272x961194 : directEndpoint [16,2,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-27 : ℤ) := by
  decide +kernel

theorem fact5x688128x961194 : directEndpoint [16,2,2] [2,2,2,2,2,2,2,2,2,1,1] = (64 : ℤ) := by
  decide +kernel

theorem fact5x2785280x3844778 : directEndpoint [16,2,2,2] [2,2,2,2,2,2,2,2,2,2,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([14,2,2,2],189),([16,2,1,1],-27),([16,2,2],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x696320x961194,fact5x950272x961194,fact5x688128x961194,by simp⟩

theorem fact5x557056x961194 : directEndpoint [16,4] [2,2,2,2,2,2,2,2,2,1,1] = (27 : ℤ) := by
  decide +kernel

theorem fact5x3702784x3844778 : directEndpoint [16,4,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-150 : ℤ) := by
  refine certified_endpoint [([14,4,1,1],-96),([16,2,1,1],-27),([16,4],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x925696x961194,fact5x950272x961194,fact5x557056x961194,by simp⟩

theorem fact5x2654208x3844778 : directEndpoint [16,4,2] [2,2,2,2,2,2,2,2,2,2,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([14,4,2],189),([16,2,2],64),([16,4],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x663552x961194,fact5x688128x961194,fact5x557056x961194,by simp⟩

theorem fact5x11042816x15379114 : directEndpoint [16,4,2,2] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (1760 : ℤ) := by
  refine certified_endpoint [([14,4,2,2],1050),([16,2,2,2],280),([16,4,1,1],-150),([16,4,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2760704x3844778,fact5x2785280x3844778,fact5x3702784x3844778,fact5x2654208x3844778,by simp⟩

theorem fact5x3801088x3844778 : directEndpoint [18,2,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem fact5x917504x961194 : directEndpoint [18,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-9 : ℤ) := by
  decide +kernel

theorem fact5x655360x961194 : directEndpoint [18,2] [2,2,2,2,2,2,2,2,2,1,1] = (8 : ℤ) := by
  decide +kernel

theorem fact5x2752512x3844778 : directEndpoint [18,2,2] [2,2,2,2,2,2,2,2,2,2,1,1] = (81 : ℤ) := by
  refine certified_endpoint [([16,2,2],64),([18,1,1],-9),([18,2],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x688128x961194,fact5x917504x961194,fact5x655360x961194,by simp⟩

theorem fact5x11141120x15379114 : directEndpoint [18,2,2,2] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (396 : ℤ) := by
  refine certified_endpoint [([16,2,2,2],280),([18,2,1,1],-35),([18,2,2],81)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2785280x3844778,fact5x3801088x3844778,fact5x2752512x3844778,by simp⟩

theorem fact5x2228224x3844778 : directEndpoint [18,4] [2,2,2,2,2,2,2,2,2,2,1,1] = (35 : ℤ) := by
  decide +kernel

theorem fact5x14811136x15379114 : directEndpoint [18,4,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-220 : ℤ) := by
  refine certified_endpoint [([16,4,1,1],-150),([18,2,1,1],-35),([18,4],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x3702784x3844778,fact5x3801088x3844778,fact5x2228224x3844778,by simp⟩

theorem fact5x10616832x15379114 : directEndpoint [18,4,2] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (396 : ℤ) := by
  refine certified_endpoint [([16,4,2],280),([18,2,2],81),([18,4],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2654208x3844778,fact5x2752512x3844778,fact5x2228224x3844778,by simp⟩

theorem fact5x44171264x61516458 : directEndpoint [18,4,2,2] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (2772 : ℤ) := by
  refine certified_endpoint [([16,4,2,2],1760),([18,2,2,2],396),([18,4,1,1],-220),([18,4,2],396)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x11042816x15379114,fact5x11141120x15379114,fact5x14811136x15379114,fact5x10616832x15379114,by simp⟩

theorem fact5x10784x16362 : directEndpoint [6,4,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (42 : ℤ) := by
  decide +kernel

theorem fact5x10880x16362 : directEndpoint [8,2,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  decide +kernel

theorem fact5x14464x16362 : directEndpoint [8,4,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (50 : ℤ) := by
  decide +kernel

theorem fact5x10368x16362 : directEndpoint [8,4,2] [2,2,2,1,1,1,1,1,1,1,1] = (228 : ℤ) := by
  decide +kernel

theorem fact5x43136x65450 : directEndpoint [8,4,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (192 : ℤ) := by
  refine certified_endpoint [([6,4,2,2],42),([8,2,2,2],-28),([8,4,1,1],50),([8,4,2],228)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10784x16362,fact5x10880x16362,fact5x14464x16362,fact5x10368x16362,by simp⟩

theorem fact5x43520x65450 : directEndpoint [10,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (4 : ℤ) := by
  decide +kernel

theorem fact5x57856x65450 : directEndpoint [10,4,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact5x41472x65450 : directEndpoint [10,4,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (364 : ℤ) := by
  decide +kernel

theorem fact5x172544x261802 : directEndpoint [10,4,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([8,4,2,2],192),([10,2,2,2],4),([10,4,1,1],0),([10,4,2],364)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x43136x65450,fact5x43520x65450,fact5x57856x65450,fact5x41472x65450,by simp⟩

theorem fact5x59392x65450 : directEndpoint [12,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (4 : ℤ) := by
  decide +kernel

theorem fact5x43008x65450 : directEndpoint [12,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (64 : ℤ) := by
  decide +kernel

theorem fact5x174080x261802 : directEndpoint [12,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (64 : ℤ) := by
  refine certified_endpoint [([10,2,2,2],4),([12,2,1,1],4),([12,2,2],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x43520x65450,fact5x59392x65450,fact5x43008x65450,by simp⟩

theorem fact5x34816x65450 : directEndpoint [12,4] [2,2,2,2,1,1,1,1,1,1,1,1] = (100 : ℤ) := by
  decide +kernel

theorem fact5x231424x261802 : directEndpoint [12,4,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-96 : ℤ) := by
  refine certified_endpoint [([10,4,1,1],0),([12,2,1,1],4),([12,4],100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x57856x65450,fact5x59392x65450,fact5x34816x65450,by simp⟩

theorem fact5x165888x261802 : directEndpoint [12,4,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (528 : ℤ) := by
  refine certified_endpoint [([10,4,2],364),([12,2,2],64),([12,4],100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x41472x65450,fact5x43008x65450,fact5x34816x65450,by simp⟩

theorem fact5x690176x1047210 : directEndpoint [12,4,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1248 : ℤ) := by
  refine certified_endpoint [([10,4,2,2],560),([12,2,2,2],64),([12,4,1,1],-96),([12,4,2],528)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x172544x261802,fact5x174080x261802,fact5x231424x261802,fact5x165888x261802,by simp⟩

theorem fact5x237568x261802 : directEndpoint [14,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact5x172032x261802 : directEndpoint [14,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (71 : ℤ) := by
  decide +kernel

theorem fact5x696320x1047210 : directEndpoint [14,2,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (155 : ℤ) := by
  refine certified_endpoint [([12,2,2,2],64),([14,2,1,1],-20),([14,2,2],71)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x174080x261802,fact5x237568x261802,fact5x172032x261802,by simp⟩

theorem fact5x139264x261802 : directEndpoint [14,4] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (124 : ℤ) := by
  decide +kernel

theorem fact5x925696x1047210 : directEndpoint [14,4,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([12,4,1,1],-96),([14,2,1,1],-20),([14,4],124)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x231424x261802,fact5x237568x261802,fact5x139264x261802,by simp⟩

theorem fact5x663552x1047210 : directEndpoint [14,4,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (723 : ℤ) := by
  refine certified_endpoint [([12,4,2],528),([14,2,2],71),([14,4],124)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x165888x261802,fact5x172032x261802,fact5x139264x261802,by simp⟩

theorem fact5x2760704x4188842 : directEndpoint [14,4,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (2366 : ℤ) := by
  refine certified_endpoint [([12,4,2,2],1248),([14,2,2,2],155),([14,4,1,1],-240),([14,4,2],723)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x690176x1047210,fact5x696320x1047210,fact5x925696x1047210,fact5x663552x1047210,by simp⟩

theorem fact5x950272x1047210 : directEndpoint [16,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem fact5x688128x1047210 : directEndpoint [16,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (80 : ℤ) := by
  decide +kernel

theorem fact5x2785280x4188842 : directEndpoint [16,2,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([14,2,2,2],155),([16,2,1,1],-45),([16,2,2],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x696320x1047210,fact5x950272x1047210,fact5x688128x1047210,by simp⟩

theorem fact5x557056x1047210 : directEndpoint [16,4] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (149 : ℤ) := by
  decide +kernel

theorem fact5x3702784x4188842 : directEndpoint [16,4,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-434 : ℤ) := by
  refine certified_endpoint [([14,4,1,1],-240),([16,2,1,1],-45),([16,4],149)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x925696x1047210,fact5x950272x1047210,fact5x557056x1047210,by simp⟩

theorem fact5x2654208x4188842 : directEndpoint [16,4,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (952 : ℤ) := by
  refine certified_endpoint [([14,4,2],723),([16,2,2],80),([16,4],149)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x663552x1047210,fact5x688128x1047210,fact5x557056x1047210,by simp⟩

theorem fact5x11042816x16755370 : directEndpoint [16,4,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (4032 : ℤ) := by
  refine certified_endpoint [([14,4,2,2],2366),([16,2,2,2],280),([16,4,1,1],-434),([16,4,2],952)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2760704x4188842,fact5x2785280x4188842,fact5x3702784x4188842,fact5x2654208x4188842,by simp⟩

theorem fact5x3801088x4188842 : directEndpoint [18,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-71 : ℤ) := by
  decide +kernel

theorem fact5x917504x1047210 : directEndpoint [18,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem fact5x655360x1047210 : directEndpoint [18,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (26 : ℤ) := by
  decide +kernel

theorem fact5x2752512x4188842 : directEndpoint [18,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (91 : ℤ) := by
  refine certified_endpoint [([16,2,2],80),([18,1,1],15),([18,2],26)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x688128x1047210,fact5x917504x1047210,fact5x655360x1047210,by simp⟩

theorem fact5x11141120x16755370 : directEndpoint [18,2,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (442 : ℤ) := by
  refine certified_endpoint [([16,2,2,2],280),([18,2,1,1],-71),([18,2,2],91)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2785280x4188842,fact5x3801088x4188842,fact5x2752512x4188842,by simp⟩

theorem fact5x2228224x4188842 : directEndpoint [18,4] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (175 : ℤ) := by
  decide +kernel

theorem fact5x14811136x16755370 : directEndpoint [18,4,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-680 : ℤ) := by
  refine certified_endpoint [([16,4,1,1],-434),([18,2,1,1],-71),([18,4],175)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x3702784x4188842,fact5x3801088x4188842,fact5x2228224x4188842,by simp⟩

theorem fact5x10616832x16755370 : directEndpoint [18,4,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1218 : ℤ) := by
  refine certified_endpoint [([16,4,2],952),([18,2,2],91),([18,4],175)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2654208x4188842,fact5x2752512x4188842,fact5x2228224x4188842,by simp⟩

theorem fact5x44171264x67021482 : directEndpoint [18,4,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (6372 : ℤ) := by
  refine certified_endpoint [([16,4,2,2],4032),([18,2,2,2],442),([18,4,1,1],-680),([18,4,2],1218)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x11042816x16755370,fact5x11141120x16755370,fact5x14811136x16755370,fact5x10616832x16755370,by simp⟩

theorem fact5x10784x16378 : directEndpoint [6,4,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (182 : ℤ) := by
  decide +kernel

theorem fact5x10880x16378 : directEndpoint [8,2,2,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (84 : ℤ) := by
  decide +kernel

theorem fact5x14464x16378 : directEndpoint [8,4,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (750 : ℤ) := by
  decide +kernel

theorem fact5x10368x16378 : directEndpoint [8,4,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (916 : ℤ) := by
  decide +kernel

theorem fact5x43136x65514 : directEndpoint [8,4,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (432 : ℤ) := by
  refine certified_endpoint [([6,4,2,2],182),([8,2,2,2],84),([8,4,1,1],750),([8,4,2],916)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10784x16378,fact5x10880x16378,fact5x14464x16378,fact5x10368x16378,by simp⟩

theorem fact5x43520x65514 : directEndpoint [10,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem fact5x57856x65514 : directEndpoint [10,4,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (868 : ℤ) := by
  decide +kernel

theorem fact5x41472x65514 : directEndpoint [10,4,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (1302 : ℤ) := by
  decide +kernel

theorem fact5x172544x262058 : directEndpoint [10,4,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (896 : ℤ) := by
  refine certified_endpoint [([8,4,2,2],432),([10,2,2,2],30),([10,4,1,1],868),([10,4,2],1302)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x43136x65514,fact5x43520x65514,fact5x57856x65514,fact5x41472x65514,by simp⟩

theorem fact5x59392x65514 : directEndpoint [12,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (242 : ℤ) := by
  decide +kernel

theorem fact5x43008x65514 : directEndpoint [12,2,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (228 : ℤ) := by
  decide +kernel

theorem fact5x174080x262058 : directEndpoint [12,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([10,2,2,2],30),([12,2,1,1],242),([12,2,2],228)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x43520x65514,fact5x59392x65514,fact5x43008x65514,by simp⟩

theorem fact5x34816x65514 : directEndpoint [12,4] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (198 : ℤ) := by
  decide +kernel

theorem fact5x231424x262058 : directEndpoint [12,4,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (912 : ℤ) := by
  refine certified_endpoint [([10,4,1,1],868),([12,2,1,1],242),([12,4],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x57856x65514,fact5x59392x65514,fact5x34816x65514,by simp⟩

theorem fact5x165888x262058 : directEndpoint [12,4,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1728 : ℤ) := by
  refine certified_endpoint [([10,4,2],1302),([12,2,2],228),([12,4],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x41472x65514,fact5x43008x65514,fact5x34816x65514,by simp⟩

theorem fact5x690176x1048234 : directEndpoint [12,4,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1728 : ℤ) := by
  refine certified_endpoint [([10,4,2,2],896),([12,2,2,2],16),([12,4,1,1],912),([12,4,2],1728)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x172544x262058,fact5x174080x262058,fact5x231424x262058,fact5x165888x262058,by simp⟩

theorem fact5x237568x262058 : directEndpoint [14,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (204 : ℤ) := by
  decide +kernel

theorem fact5x172032x262058 : directEndpoint [14,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (233 : ℤ) := by
  decide +kernel

theorem fact5x696320x1048234 : directEndpoint [14,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (45 : ℤ) := by
  refine certified_endpoint [([12,2,2,2],16),([14,2,1,1],204),([14,2,2],233)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x174080x262058,fact5x237568x262058,fact5x172032x262058,by simp⟩

theorem fact5x139264x262058 : directEndpoint [14,4] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (236 : ℤ) := by
  decide +kernel

theorem fact5x925696x1048234 : directEndpoint [14,4,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (880 : ℤ) := by
  refine certified_endpoint [([12,4,1,1],912),([14,2,1,1],204),([14,4],236)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x231424x262058,fact5x237568x262058,fact5x139264x262058,by simp⟩

theorem fact5x663552x1048234 : directEndpoint [14,4,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2197 : ℤ) := by
  refine certified_endpoint [([12,4,2],1728),([14,2,2],233),([14,4],236)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x165888x262058,fact5x172032x262058,fact5x139264x262058,by simp⟩

theorem fact5x2760704x4192938 : directEndpoint [14,4,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (3090 : ℤ) := by
  refine certified_endpoint [([12,4,2,2],1728),([14,2,2,2],45),([14,4,1,1],880),([14,4,2],2197)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x690176x1048234,fact5x696320x1048234,fact5x925696x1048234,fact5x663552x1048234,by simp⟩

theorem fact5x950272x1048234 : directEndpoint [16,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (165 : ℤ) := by
  decide +kernel

theorem fact5x688128x1048234 : directEndpoint [16,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (240 : ℤ) := by
  decide +kernel

theorem fact5x2785280x4192938 : directEndpoint [16,2,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([14,2,2,2],45),([16,2,1,1],165),([16,2,2],240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x696320x1048234,fact5x950272x1048234,fact5x688128x1048234,by simp⟩

theorem fact5x557056x1048234 : directEndpoint [16,4] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (275 : ℤ) := by
  decide +kernel

theorem fact5x3702784x4192938 : directEndpoint [16,4,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (770 : ℤ) := by
  refine certified_endpoint [([14,4,1,1],880),([16,2,1,1],165),([16,4],275)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x925696x1048234,fact5x950272x1048234,fact5x557056x1048234,by simp⟩

theorem fact5x2654208x4192938 : directEndpoint [16,4,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2712 : ℤ) := by
  refine certified_endpoint [([14,4,2],2197),([16,2,2],240),([16,4],275)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x663552x1048234,fact5x688128x1048234,fact5x557056x1048234,by simp⟩

theorem fact5x11042816x16771754 : directEndpoint [16,4,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (5152 : ℤ) := by
  refine certified_endpoint [([14,4,2,2],3090),([16,2,2,2],120),([16,4,1,1],770),([16,4,2],2712)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2760704x4192938,fact5x2785280x4192938,fact5x3702784x4192938,fact5x2654208x4192938,by simp⟩

theorem fact5x3801088x4192938 : directEndpoint [18,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (125 : ℤ) := by
  decide +kernel

theorem fact5x917504x1048234 : directEndpoint [18,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (31 : ℤ) := by
  decide +kernel

theorem fact5x655360x1048234 : directEndpoint [18,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (40 : ℤ) := by
  decide +kernel

theorem fact5x2752512x4192938 : directEndpoint [18,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (249 : ℤ) := by
  refine certified_endpoint [([16,2,2],240),([18,1,1],31),([18,2],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x688128x1048234,fact5x917504x1048234,fact5x655360x1048234,by simp⟩

theorem fact5x11141120x16771754 : directEndpoint [18,2,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (244 : ℤ) := by
  refine certified_endpoint [([16,2,2,2],120),([18,2,1,1],125),([18,2,2],249)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2785280x4192938,fact5x3801088x4192938,fact5x2752512x4192938,by simp⟩

theorem fact5x2228224x4192938 : directEndpoint [18,4] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (315 : ℤ) := by
  decide +kernel

theorem fact5x14811136x16771754 : directEndpoint [18,4,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (580 : ℤ) := by
  refine certified_endpoint [([16,4,1,1],770),([18,2,1,1],125),([18,4],315)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x3702784x4192938,fact5x3801088x4192938,fact5x2228224x4192938,by simp⟩

theorem fact5x10616832x16771754 : directEndpoint [18,4,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (3276 : ℤ) := by
  refine certified_endpoint [([16,4,2],2712),([18,2,2],249),([18,4],315)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2654208x4192938,fact5x2752512x4192938,fact5x2228224x4192938,by simp⟩

theorem fact5x44171264x67087018 : directEndpoint [18,4,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (8092 : ℤ) := by
  refine certified_endpoint [([16,4,2,2],5152),([18,2,2,2],244),([18,4,1,1],580),([18,4,2],3276)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x11042816x16771754,fact5x11141120x16771754,fact5x14811136x16771754,fact5x10616832x16771754,by simp⟩

theorem fact5x10768x16042 : directEndpoint [5,5,2,2] [2,2,2,2,2,1,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem fact5x10816x16042 : directEndpoint [7,3,2,2] [2,2,2,2,2,1,1,1,1] = (52 : ℤ) := by
  decide +kernel

theorem fact5x14400x16042 : directEndpoint [7,5,1,1] [2,2,2,2,2,1,1,1,1] = (-36 : ℤ) := by
  decide +kernel

theorem fact5x10304x16042 : directEndpoint [7,5,2] [2,2,2,2,2,1,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem fact5x43072x64170 : directEndpoint [7,5,2,2] [2,2,2,2,2,2,1,1,1,1] = (128 : ℤ) := by
  refine certified_endpoint [([5,5,2,2],10),([7,3,2,2],52),([7,5,1,1],-36),([7,5,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10768x16042,fact5x10816x16042,fact5x14400x16042,fact5x10304x16042,by simp⟩

theorem fact5x43264x64170 : directEndpoint [9,3,2,2] [2,2,2,2,2,2,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem fact5x57600x64170 : directEndpoint [9,5,1,1] [2,2,2,2,2,2,1,1,1,1] = (-100 : ℤ) := by
  decide +kernel

theorem fact5x41216x64170 : directEndpoint [9,5,2] [2,2,2,2,2,2,1,1,1,1] = (72 : ℤ) := by
  decide +kernel

theorem fact5x172288x256682 : directEndpoint [9,5,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([7,5,2,2],128),([9,3,2,2],120),([9,5,1,1],-100),([9,5,2],72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x43072x64170,fact5x43264x64170,fact5x57600x64170,fact5x41216x64170,by simp⟩

theorem fact5x58368x64170 : directEndpoint [11,3,1,1] [2,2,2,2,2,2,1,1,1,1] = (-72 : ℤ) := by
  decide +kernel

theorem fact5x41984x64170 : directEndpoint [11,3,2] [2,2,2,2,2,2,1,1,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact5x173056x256682 : directEndpoint [11,3,2,2] [2,2,2,2,2,2,2,1,1,1,1] = (228 : ℤ) := by
  refine certified_endpoint [([9,3,2,2],120),([11,3,1,1],-72),([11,3,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x43264x64170,fact5x58368x64170,fact5x41984x64170,by simp⟩

theorem fact5x33792x64170 : directEndpoint [11,5] [2,2,2,2,2,2,1,1,1,1] = (32 : ℤ) := by
  decide +kernel

theorem fact5x230400x256682 : directEndpoint [11,5,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-204 : ℤ) := by
  refine certified_endpoint [([9,5,1,1],-100),([11,3,1,1],-72),([11,5],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x57600x64170,fact5x58368x64170,fact5x33792x64170,by simp⟩

theorem fact5x164864x256682 : directEndpoint [11,5,2] [2,2,2,2,2,2,2,1,1,1,1] = (140 : ℤ) := by
  decide +kernel

theorem fact5x689152x1026730 : directEndpoint [11,5,2,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (992 : ℤ) := by
  refine certified_endpoint [([9,5,2,2],420),([11,3,2,2],228),([11,5,1,1],-204),([11,5,2],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x172288x256682,fact5x173056x256682,fact5x230400x256682,fact5x164864x256682,by simp⟩

theorem fact5x61440x64170 : directEndpoint [13,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (-17 : ℤ) := by
  decide +kernel

theorem fact5x36864x64170 : directEndpoint [13,3] [2,2,2,2,2,2,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem fact5x233472x256682 : directEndpoint [13,3,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-105 : ℤ) := by
  refine certified_endpoint [([11,3,1,1],-72),([13,1,1,1],-17),([13,3],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x58368x64170,fact5x61440x64170,fact5x36864x64170,by simp⟩

theorem fact5x167936x256682 : directEndpoint [13,3,2] [2,2,2,2,2,2,2,1,1,1,1] = (52 : ℤ) := by
  decide +kernel

theorem fact5x692224x1026730 : directEndpoint [13,3,2,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (385 : ℤ) := by
  refine certified_endpoint [([11,3,2,2],228),([13,3,1,1],-105),([13,3,2],52)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x173056x256682,fact5x233472x256682,fact5x167936x256682,by simp⟩

theorem fact5x135168x256682 : directEndpoint [13,5] [2,2,2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  decide +kernel

theorem fact5x921600x1026730 : directEndpoint [13,5,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-357 : ℤ) := by
  refine certified_endpoint [([11,5,1,1],-204),([13,3,1,1],-105),([13,5],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x230400x256682,fact5x233472x256682,fact5x135168x256682,by simp⟩

theorem fact5x659456x1026730 : directEndpoint [13,5,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (240 : ℤ) := by
  refine certified_endpoint [([11,5,2],140),([13,3,2],52),([13,5],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x164864x256682,fact5x167936x256682,fact5x135168x256682,by simp⟩

theorem fact5x2756608x4106922 : directEndpoint [13,5,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (1974 : ℤ) := by
  refine certified_endpoint [([11,5,2,2],992),([13,3,2,2],385),([13,5,1,1],-357),([13,5,2],240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x689152x1026730,fact5x692224x1026730,fact5x921600x1026730,fact5x659456x1026730,by simp⟩

theorem fact5x245760x256682 : directEndpoint [15,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact5x147456x256682 : directEndpoint [15,3] [2,2,2,2,2,2,2,1,1,1,1] = (19 : ℤ) := by
  decide +kernel

theorem fact5x933888x1026730 : directEndpoint [15,3,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([13,3,1,1],-105),([15,1,1,1],-20),([15,3],19)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x233472x256682,fact5x245760x256682,fact5x147456x256682,by simp⟩

theorem fact5x671744x1026730 : directEndpoint [15,3,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (71 : ℤ) := by
  decide +kernel

theorem fact5x2768896x4106922 : directEndpoint [15,3,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (600 : ℤ) := by
  refine certified_endpoint [([13,3,2,2],385),([15,3,1,1],-144),([15,3,2],71)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x692224x1026730,fact5x933888x1026730,fact5x671744x1026730,by simp⟩

theorem fact5x540672x1026730 : directEndpoint [15,5] [2,2,2,2,2,2,2,2,1,1,1,1] = (67 : ℤ) := by
  decide +kernel

theorem fact5x3686400x4106922 : directEndpoint [15,5,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-568 : ℤ) := by
  refine certified_endpoint [([13,5,1,1],-357),([15,3,1,1],-144),([15,5],67)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x921600x1026730,fact5x933888x1026730,fact5x540672x1026730,by simp⟩

theorem fact5x2637824x4106922 : directEndpoint [15,5,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (378 : ℤ) := by
  refine certified_endpoint [([13,5,2],240),([15,3,2],71),([15,5],67)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x659456x1026730,fact5x671744x1026730,fact5x540672x1026730,by simp⟩

theorem fact5x11026432x16427690 : directEndpoint [15,5,2,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (3520 : ℤ) := by
  refine certified_endpoint [([13,5,2,2],1974),([15,3,2,2],600),([15,5,1,1],-568),([15,5,2],378)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2756608x4106922,fact5x2768896x4106922,fact5x3686400x4106922,fact5x2637824x4106922,by simp⟩

theorem fact5x983040x1026730 : directEndpoint [17,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-23 : ℤ) := by
  decide +kernel

theorem fact5x589824x1026730 : directEndpoint [17,3] [2,2,2,2,2,2,2,2,1,1,1,1] = (22 : ℤ) := by
  decide +kernel

theorem fact5x3735552x4106922 : directEndpoint [17,3,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-189 : ℤ) := by
  refine certified_endpoint [([15,3,1,1],-144),([17,1,1,1],-23),([17,3],22)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x933888x1026730,fact5x983040x1026730,fact5x589824x1026730,by simp⟩

theorem fact5x2686976x4106922 : directEndpoint [17,3,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (93 : ℤ) := by
  decide +kernel

theorem fact5x11075584x16427690 : directEndpoint [17,3,2,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (882 : ℤ) := by
  refine certified_endpoint [([15,3,2,2],600),([17,3,1,1],-189),([17,3,2],93)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2768896x4106922,fact5x3735552x4106922,fact5x2686976x4106922,by simp⟩

theorem fact5x2162688x4106922 : directEndpoint [17,5] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (89 : ℤ) := by
  decide +kernel

theorem fact5x14745600x16427690 : directEndpoint [17,5,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-846 : ℤ) := by
  refine certified_endpoint [([15,5,1,1],-568),([17,3,1,1],-189),([17,5],89)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x3686400x4106922,fact5x3735552x4106922,fact5x2162688x4106922,by simp⟩

theorem fact5x10551296x16427690 : directEndpoint [17,5,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([15,5,2],378),([17,3,2],93),([17,5],89)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2637824x4106922,fact5x2686976x4106922,fact5x2162688x4106922,by simp⟩

theorem fact5x44105728x65710762 : directEndpoint [17,5,2,2] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (5808 : ℤ) := by
  refine certified_endpoint [([15,5,2,2],3520),([17,3,2,2],882),([17,5,1,1],-846),([17,5,2],560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x11026432x16427690,fact5x11075584x16427690,fact5x14745600x16427690,fact5x10551296x16427690,by simp⟩

private theorem ready44 : reuseEndpoint [(([18,4,2,2],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),3432),(([18,4,2,2],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),5040),(([18,4,2,2],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),2772),(([18,4,2,2],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),6372),(([18,4,2,2],[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]),8092),(([17,5,2,2],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),5808)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x44171264x65710762,fact5x44171264x66759338,fact5x44171264x61516458,fact5x44171264x67021482,fact5x44171264x67087018,fact5x44105728x65710762,by simp⟩

theorem fact5x10528x16042 : directEndpoint [6,3,3,2] [2,2,2,2,2,1,1,1,1] = (-25 : ℤ) := by
  decide +kernel

theorem fact5x9344x16042 : directEndpoint [8,3,3] [2,2,2,2,2,1,1,1,1] = (-3 : ℤ) := by
  decide +kernel

theorem fact5x42112x64170 : directEndpoint [8,3,3,2] [2,2,2,2,2,2,1,1,1,1] = (-72 : ℤ) := by
  refine certified_endpoint [([6,3,3,2],-25),([8,2,2,2],44),([8,3,3],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10528x16042,fact5x10880x16042,fact5x9344x16042,by simp⟩

theorem fact5x37376x64170 : directEndpoint [10,3,3] [2,2,2,2,2,2,1,1,1,1] = (-16 : ℤ) := by
  decide +kernel

theorem fact5x168448x256682 : directEndpoint [10,3,3,2] [2,2,2,2,2,2,2,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([8,3,3,2],-72),([10,2,2,2],80),([10,3,3],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x42112x64170,fact5x43520x64170,fact5x37376x64170,by simp⟩

theorem fact5x51200x64170 : directEndpoint [12,3,1] [2,2,2,2,2,2,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact5x149504x256682 : directEndpoint [12,3,3] [2,2,2,2,2,2,2,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([10,3,3],-16),([12,2,2],24),([12,3,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x37376x64170,fact5x43008x64170,fact5x51200x64170,by simp⟩

theorem fact5x673792x1026730 : directEndpoint [12,3,3,2] [2,2,2,2,2,2,2,2,1,1,1,1] = (-340 : ℤ) := by
  refine certified_endpoint [([10,3,3,2],-168),([12,2,2,2],132),([12,3,3],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x168448x256682,fact5x174080x256682,fact5x149504x256682,by simp⟩

theorem fact5x204800x256682 : directEndpoint [14,3,1] [2,2,2,2,2,2,2,1,1,1,1] = (-3 : ℤ) := by
  decide +kernel

theorem fact5x598016x1026730 : directEndpoint [14,3,3] [2,2,2,2,2,2,2,2,1,1,1,1] = (-78 : ℤ) := by
  refine certified_endpoint [([12,3,3],-40),([14,2,2],35),([14,3,1],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x149504x256682,fact5x172032x256682,fact5x204800x256682,by simp⟩

theorem fact5x2695168x4106922 : directEndpoint [14,3,3,2] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-621 : ℤ) := by
  refine certified_endpoint [([12,3,3,2],-340),([14,2,2,2],203),([14,3,3],-78)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x673792x1026730,fact5x696320x1026730,fact5x598016x1026730,by simp⟩

theorem fact5x819200x1026730 : directEndpoint [16,3,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-7 : ℤ) := by
  decide +kernel

theorem fact5x2392064x4106922 : directEndpoint [16,3,3] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-133 : ℤ) := by
  refine certified_endpoint [([14,3,3],-78),([16,2,2],48),([16,3,1],-7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x598016x1026730,fact5x688128x1026730,fact5x819200x1026730,by simp⟩

theorem fact5x10780672x16427690 : directEndpoint [16,3,3,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-1050 : ℤ) := by
  refine certified_endpoint [([14,3,3,2],-621),([16,2,2,2],296),([16,3,3],-133)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2695168x4106922,fact5x2785280x4106922,fact5x2392064x4106922,by simp⟩

theorem fact5x3276800x4106922 : directEndpoint [18,3,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-12 : ℤ) := by
  decide +kernel

theorem fact5x9568256x16427690 : directEndpoint [18,3,3] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-208 : ℤ) := by
  refine certified_endpoint [([16,3,3],-133),([18,2,2],63),([18,3,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2392064x4106922,fact5x2752512x4106922,fact5x3276800x4106922,by simp⟩

theorem fact5x43122688x65710762 : directEndpoint [18,3,3,2] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-1672 : ℤ) := by
  refine certified_endpoint [([16,3,3,2],-1050),([18,2,2,2],414),([18,3,3],-208)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10780672x16427690,fact5x11141120x16427690,fact5x9568256x16427690,by simp⟩

theorem fact5x10528x16298 : directEndpoint [6,3,3,2] [2,2,2,2,1,1,1,1,1,1] = (11 : ℤ) := by
  decide +kernel

theorem fact5x9344x16298 : directEndpoint [8,3,3] [2,2,2,2,1,1,1,1,1,1] = (39 : ℤ) := by
  decide +kernel

theorem fact5x42112x65194 : directEndpoint [8,3,3,2] [2,2,2,2,2,1,1,1,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([6,3,3,2],11),([8,2,2,2],44),([8,3,3],39)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10528x16298,fact5x10880x16298,fact5x9344x16298,by simp⟩

theorem fact5x37376x65194 : directEndpoint [10,3,3] [2,2,2,2,2,1,1,1,1,1,1] = (60 : ℤ) := by
  decide +kernel

theorem fact5x168448x260778 : directEndpoint [10,3,3,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([8,3,3,2],6),([10,2,2,2],90),([10,3,3],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x42112x65194,fact5x43520x65194,fact5x37376x65194,by simp⟩

theorem fact5x51200x65194 : directEndpoint [12,3,1] [2,2,2,2,2,1,1,1,1,1,1] = (40 : ℤ) := by
  decide +kernel

theorem fact5x149504x260778 : directEndpoint [12,3,3] [2,2,2,2,2,2,1,1,1,1,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([10,3,3],60),([12,2,2],20),([12,3,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x37376x65194,fact5x43008x65194,fact5x51200x65194,by simp⟩

theorem fact5x673792x1043114 : directEndpoint [12,3,3,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-100 : ℤ) := by
  refine certified_endpoint [([10,3,3,2],-24),([12,2,2,2],156),([12,3,3],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x168448x260778,fact5x174080x260778,fact5x149504x260778,by simp⟩

theorem fact5x204800x260778 : directEndpoint [14,3,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (45 : ℤ) := by
  decide +kernel

theorem fact5x598016x1043114 : directEndpoint [14,3,3] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (96 : ℤ) := by
  refine certified_endpoint [([12,3,3],80),([14,2,2],29),([14,3,1],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x149504x260778,fact5x172032x260778,fact5x204800x260778,by simp⟩

theorem fact5x2695168x4172458 : directEndpoint [14,3,3,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-249 : ℤ) := by
  refine certified_endpoint [([12,3,3,2],-100),([14,2,2,2],245),([14,3,3],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x673792x1043114,fact5x696320x1043114,fact5x598016x1043114,by simp⟩

theorem fact5x819200x1043114 : directEndpoint [16,3,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (49 : ℤ) := by
  decide +kernel

theorem fact5x2392064x4172458 : directEndpoint [16,3,3] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (105 : ℤ) := by
  refine certified_endpoint [([14,3,3],96),([16,2,2],40),([16,3,1],49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x598016x1043114,fact5x688128x1043114,fact5x819200x1043114,by simp⟩

theorem fact5x10780672x16689834 : directEndpoint [16,3,3,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-504 : ℤ) := by
  refine certified_endpoint [([14,3,3,2],-249),([16,2,2,2],360),([16,3,3],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2695168x4172458,fact5x2785280x4172458,fact5x2392064x4172458,by simp⟩

theorem fact5x3276800x4172458 : directEndpoint [18,3,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (52 : ℤ) := by
  decide +kernel

theorem fact5x9568256x16689834 : directEndpoint [18,3,3] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (104 : ℤ) := by
  refine certified_endpoint [([16,3,3],105),([18,2,2],53),([18,3,1],52)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2392064x4172458,fact5x2752512x4172458,fact5x3276800x4172458,by simp⟩

theorem fact5x43122688x66759338 : directEndpoint [18,3,3,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-904 : ℤ) := by
  refine certified_endpoint [([16,3,3,2],-504),([18,2,2,2],504),([18,3,3],104)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10780672x16689834,fact5x11141120x16689834,fact5x9568256x16689834,by simp⟩

theorem fact5x10528x15018 : directEndpoint [6,3,3,2] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem fact5x9344x15018 : directEndpoint [8,3,3] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem fact5x42112x60074 : directEndpoint [8,3,3,2] [2,2,2,2,2,2,2,1,1] = (-126 : ℤ) := by
  refine certified_endpoint [([6,3,3,2],-45),([8,2,2,2],36),([8,3,3],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10528x15018,fact5x10880x15018,fact5x9344x15018,by simp⟩

theorem fact5x37376x60074 : directEndpoint [10,3,3] [2,2,2,2,2,2,2,1,1] = (-84 : ℤ) := by
  decide +kernel

theorem fact5x168448x240298 : directEndpoint [10,3,3,2] [2,2,2,2,2,2,2,2,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([8,3,3,2],-126),([10,2,2,2],70),([10,3,3],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x42112x60074,fact5x43520x60074,fact5x37376x60074,by simp⟩

theorem fact5x51200x60074 : directEndpoint [12,3,1] [2,2,2,2,2,2,2,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact5x149504x240298 : directEndpoint [12,3,3] [2,2,2,2,2,2,2,2,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([10,3,3],-84),([12,2,2],36),([12,3,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x37376x60074,fact5x43008x60074,fact5x51200x60074,by simp⟩

theorem fact5x673792x961194 : directEndpoint [12,3,3,2] [2,2,2,2,2,2,2,2,2,1,1] = (-540 : ℤ) := by
  refine certified_endpoint [([10,3,3,2],-280),([12,2,2,2],120),([12,3,3],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x168448x240298,fact5x174080x240298,fact5x149504x240298,by simp⟩

theorem fact5x204800x240298 : directEndpoint [14,3,1] [2,2,2,2,2,2,2,2,1,1] = (-27 : ℤ) := by
  decide +kernel

theorem fact5x598016x961194 : directEndpoint [14,3,3] [2,2,2,2,2,2,2,2,2,1,1] = (-216 : ℤ) := by
  refine certified_endpoint [([12,3,3],-140),([14,2,2],49),([14,3,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x149504x240298,fact5x172032x240298,fact5x204800x240298,by simp⟩

theorem fact5x2695168x3844778 : directEndpoint [14,3,3,2] [2,2,2,2,2,2,2,2,2,2,1,1] = (-945 : ℤ) := by
  refine certified_endpoint [([12,3,3,2],-540),([14,2,2,2],189),([14,3,3],-216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x673792x961194,fact5x696320x961194,fact5x598016x961194,by simp⟩

theorem fact5x819200x961194 : directEndpoint [16,3,1] [2,2,2,2,2,2,2,2,2,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem fact5x2392064x3844778 : directEndpoint [16,3,3] [2,2,2,2,2,2,2,2,2,2,1,1] = (-315 : ℤ) := by
  refine certified_endpoint [([14,3,3],-216),([16,2,2],64),([16,3,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x598016x961194,fact5x688128x961194,fact5x819200x961194,by simp⟩

theorem fact5x10780672x15379114 : directEndpoint [16,3,3,2] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-1540 : ℤ) := by
  refine certified_endpoint [([14,3,3,2],-945),([16,2,2,2],280),([16,3,3],-315)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2695168x3844778,fact5x2785280x3844778,fact5x2392064x3844778,by simp⟩

theorem fact5x3276800x3844778 : directEndpoint [18,3,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-44 : ℤ) := by
  decide +kernel

theorem fact5x9568256x15379114 : directEndpoint [18,3,3] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-440 : ℤ) := by
  refine certified_endpoint [([16,3,3],-315),([18,2,2],81),([18,3,1],-44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2392064x3844778,fact5x2752512x3844778,fact5x3276800x3844778,by simp⟩

theorem fact5x43122688x61516458 : directEndpoint [18,3,3,2] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (-2376 : ℤ) := by
  refine certified_endpoint [([16,3,3,2],-1540),([18,2,2,2],396),([18,3,3],-440)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10780672x15379114,fact5x11141120x15379114,fact5x9568256x15379114,by simp⟩

theorem fact5x10528x16362 : directEndpoint [6,3,3,2] [2,2,2,1,1,1,1,1,1,1,1] = (119 : ℤ) := by
  decide +kernel

theorem fact5x9344x16362 : directEndpoint [8,3,3] [2,2,2,1,1,1,1,1,1,1,1] = (105 : ℤ) := by
  decide +kernel

theorem fact5x42112x65450 : directEndpoint [8,3,3,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([6,3,3,2],119),([8,2,2,2],-28),([8,3,3],105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10528x16362,fact5x10880x16362,fact5x9344x16362,by simp⟩

theorem fact5x37376x65450 : directEndpoint [10,3,3] [2,2,2,2,1,1,1,1,1,1,1,1] = (176 : ℤ) := by
  decide +kernel

theorem fact5x168448x261802 : directEndpoint [10,3,3,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (424 : ℤ) := by
  refine certified_endpoint [([8,3,3,2],252),([10,2,2,2],4),([10,3,3],176)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x42112x65450,fact5x43520x65450,fact5x37376x65450,by simp⟩

theorem fact5x51200x65450 : directEndpoint [12,3,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (148 : ℤ) := by
  decide +kernel

theorem fact5x149504x261802 : directEndpoint [12,3,3] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (260 : ℤ) := by
  refine certified_endpoint [([10,3,3],176),([12,2,2],64),([12,3,1],148)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x37376x65450,fact5x43008x65450,fact5x51200x65450,by simp⟩

theorem fact5x673792x1047210 : directEndpoint [12,3,3,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (620 : ℤ) := by
  refine certified_endpoint [([10,3,3,2],424),([12,2,2,2],64),([12,3,3],260)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x168448x261802,fact5x174080x261802,fact5x149504x261802,by simp⟩

theorem fact5x204800x261802 : directEndpoint [14,3,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (165 : ℤ) := by
  decide +kernel

theorem fact5x598016x1047210 : directEndpoint [14,3,3] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (354 : ℤ) := by
  refine certified_endpoint [([12,3,3],260),([14,2,2],71),([14,3,1],165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x149504x261802,fact5x172032x261802,fact5x204800x261802,by simp⟩

theorem fact5x2695168x4188842 : directEndpoint [14,3,3,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (819 : ℤ) := by
  refine certified_endpoint [([12,3,3,2],620),([14,2,2,2],155),([14,3,3],354)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x673792x1047210,fact5x696320x1047210,fact5x598016x1047210,by simp⟩

theorem fact5x819200x1047210 : directEndpoint [16,3,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (181 : ℤ) := by
  decide +kernel

theorem fact5x2392064x4188842 : directEndpoint [16,3,3] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (455 : ℤ) := by
  refine certified_endpoint [([14,3,3],354),([16,2,2],80),([16,3,1],181)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x598016x1047210,fact5x688128x1047210,fact5x819200x1047210,by simp⟩

theorem fact5x10780672x16755370 : directEndpoint [16,3,3,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (994 : ℤ) := by
  refine certified_endpoint [([14,3,3,2],819),([16,2,2,2],280),([16,3,3],455)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2695168x4188842,fact5x2785280x4188842,fact5x2392064x4188842,by simp⟩

theorem fact5x3276800x4188842 : directEndpoint [18,3,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (196 : ℤ) := by
  decide +kernel

theorem fact5x9568256x16755370 : directEndpoint [18,3,3] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([16,3,3],455),([18,2,2],91),([18,3,1],196)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2392064x4188842,fact5x2752512x4188842,fact5x3276800x4188842,by simp⟩

theorem fact5x43122688x67021482 : directEndpoint [18,3,3,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1112 : ℤ) := by
  refine certified_endpoint [([16,3,3,2],994),([18,2,2,2],442),([18,3,3],560)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10780672x16755370,fact5x11141120x16755370,fact5x9568256x16755370,by simp⟩

theorem fact5x10528x16378 : directEndpoint [6,3,3,2] [2,2,1,1,1,1,1,1,1,1,1,1] = (35 : ℤ) := by
  decide +kernel

theorem fact5x9344x16378 : directEndpoint [8,3,3] [2,2,1,1,1,1,1,1,1,1,1,1] = (427 : ℤ) := by
  decide +kernel

theorem fact5x42112x65514 : directEndpoint [8,3,3,2] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (378 : ℤ) := by
  refine certified_endpoint [([6,3,3,2],35),([8,2,2,2],84),([8,3,3],427)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10528x16378,fact5x10880x16378,fact5x9344x16378,by simp⟩

theorem fact5x37376x65514 : directEndpoint [10,3,3] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (588 : ℤ) := by
  decide +kernel

theorem fact5x168448x262058 : directEndpoint [10,3,3,2] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (936 : ℤ) := by
  refine certified_endpoint [([8,3,3,2],378),([10,2,2,2],30),([10,3,3],588)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x42112x65514,fact5x43520x65514,fact5x37376x65514,by simp⟩

theorem fact5x51200x65514 : directEndpoint [12,3,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (420 : ℤ) := by
  decide +kernel

theorem fact5x149504x262058 : directEndpoint [12,3,3] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (780 : ℤ) := by
  refine certified_endpoint [([10,3,3],588),([12,2,2],228),([12,3,1],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x37376x65514,fact5x43008x65514,fact5x51200x65514,by simp⟩

theorem fact5x673792x1048234 : directEndpoint [12,3,3,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1700 : ℤ) := by
  refine certified_endpoint [([10,3,3,2],936),([12,2,2,2],16),([12,3,3],780)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x168448x262058,fact5x174080x262058,fact5x149504x262058,by simp⟩

theorem fact5x204800x262058 : directEndpoint [14,3,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (453 : ℤ) := by
  decide +kernel

theorem fact5x598016x1048234 : directEndpoint [14,3,3] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1000 : ℤ) := by
  refine certified_endpoint [([12,3,3],780),([14,2,2],233),([14,3,1],453)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x149504x262058,fact5x172032x262058,fact5x204800x262058,by simp⟩

theorem fact5x2695168x4192938 : directEndpoint [14,3,3,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2655 : ℤ) := by
  refine certified_endpoint [([12,3,3,2],1700),([14,2,2,2],45),([14,3,3],1000)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x673792x1048234,fact5x696320x1048234,fact5x598016x1048234,by simp⟩

theorem fact5x819200x1048234 : directEndpoint [16,3,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (485 : ℤ) := by
  decide +kernel

theorem fact5x2392064x4192938 : directEndpoint [16,3,3] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1245 : ℤ) := by
  refine certified_endpoint [([14,3,3],1000),([16,2,2],240),([16,3,1],485)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x598016x1048234,fact5x688128x1048234,fact5x819200x1048234,by simp⟩

theorem fact5x10780672x16771754 : directEndpoint [16,3,3,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (3780 : ℤ) := by
  refine certified_endpoint [([14,3,3,2],2655),([16,2,2,2],120),([16,3,3],1245)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2695168x4192938,fact5x2785280x4192938,fact5x2392064x4192938,by simp⟩

theorem fact5x3276800x4192938 : directEndpoint [18,3,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (516 : ℤ) := by
  decide +kernel

theorem fact5x9568256x16771754 : directEndpoint [18,3,3] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1512 : ℤ) := by
  refine certified_endpoint [([16,3,3],1245),([18,2,2],249),([18,3,1],516)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2392064x4192938,fact5x2752512x4192938,fact5x3276800x4192938,by simp⟩

theorem fact5x43122688x67087018 : directEndpoint [18,3,3,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (5048 : ℤ) := by
  refine certified_endpoint [([16,3,3,2],3780),([18,2,2,2],244),([18,3,3],1512)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10780672x16771754,fact5x11141120x16771754,fact5x9568256x16771754,by simp⟩

theorem fact5x10528x10922 : directEndpoint [6,3,3,2] [2,2,2,2,2,2,2] = (-105 : ℤ) := by
  decide +kernel

theorem fact5x10880x10922 : directEndpoint [8,2,2,2] [2,2,2,2,2,2,2] = (84 : ℤ) := by
  decide +kernel

theorem fact5x9344x10922 : directEndpoint [8,3,3] [2,2,2,2,2,2,2] = (-63 : ℤ) := by
  decide +kernel

theorem fact5x42112x43690 : directEndpoint [8,3,3,2] [2,2,2,2,2,2,2,2] = (-252 : ℤ) := by
  refine certified_endpoint [([6,3,3,2],-105),([8,2,2,2],84),([8,3,3],-63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10528x10922,fact5x10880x10922,fact5x9344x10922,by simp⟩

theorem fact5x43520x43690 : directEndpoint [10,2,2,2] [2,2,2,2,2,2,2,2] = (140 : ℤ) := by
  decide +kernel

theorem fact5x37376x43690 : directEndpoint [10,3,3] [2,2,2,2,2,2,2,2] = (-112 : ℤ) := by
  decide +kernel

theorem fact5x168448x174762 : directEndpoint [10,3,3,2] [2,2,2,2,2,2,2,2,2] = (-504 : ℤ) := by
  refine certified_endpoint [([8,3,3,2],-252),([10,2,2,2],140),([10,3,3],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x42112x43690,fact5x43520x43690,fact5x37376x43690,by simp⟩

theorem fact5x59392x43690 : directEndpoint [12,2,1,1] [2,2,2,2,2,2,2,2] = (-28 : ℤ) := by
  decide +kernel

theorem fact5x43008x43690 : directEndpoint [12,2,2] [2,2,2,2,2,2,2,2] = (48 : ℤ) := by
  decide +kernel

theorem fact5x174080x174762 : directEndpoint [12,2,2,2] [2,2,2,2,2,2,2,2,2] = (216 : ℤ) := by
  refine certified_endpoint [([10,2,2,2],140),([12,2,1,1],-28),([12,2,2],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x43520x43690,fact5x59392x43690,fact5x43008x43690,by simp⟩

theorem fact5x51200x43690 : directEndpoint [12,3,1] [2,2,2,2,2,2,2,2] = (-20 : ℤ) := by
  decide +kernel

theorem fact5x149504x174762 : directEndpoint [12,3,3] [2,2,2,2,2,2,2,2,2] = (-180 : ℤ) := by
  refine certified_endpoint [([10,3,3],-112),([12,2,2],48),([12,3,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x37376x43690,fact5x43008x43690,fact5x51200x43690,by simp⟩

theorem fact5x673792x699050 : directEndpoint [12,3,3,2] [2,2,2,2,2,2,2,2,2,2] = (-900 : ℤ) := by
  refine certified_endpoint [([10,3,3,2],-504),([12,2,2,2],216),([12,3,3],-180)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x168448x174762,fact5x174080x174762,fact5x149504x174762,by simp⟩

theorem fact5x237568x174762 : directEndpoint [14,2,1,1] [2,2,2,2,2,2,2,2,2] = (-36 : ℤ) := by
  decide +kernel

theorem fact5x172032x174762 : directEndpoint [14,2,2] [2,2,2,2,2,2,2,2,2] = (63 : ℤ) := by
  decide +kernel

theorem fact5x696320x699050 : directEndpoint [14,2,2,2] [2,2,2,2,2,2,2,2,2,2] = (315 : ℤ) := by
  refine certified_endpoint [([12,2,2,2],216),([14,2,1,1],-36),([14,2,2],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x174080x174762,fact5x237568x174762,fact5x172032x174762,by simp⟩

theorem fact5x204800x174762 : directEndpoint [14,3,1] [2,2,2,2,2,2,2,2,2] = (-27 : ℤ) := by
  decide +kernel

theorem fact5x598016x699050 : directEndpoint [14,3,3] [2,2,2,2,2,2,2,2,2,2] = (-270 : ℤ) := by
  refine certified_endpoint [([12,3,3],-180),([14,2,2],63),([14,3,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x149504x174762,fact5x172032x174762,fact5x204800x174762,by simp⟩

theorem fact5x2695168x2796202 : directEndpoint [14,3,3,2] [2,2,2,2,2,2,2,2,2,2,2] = (-1485 : ℤ) := by
  refine certified_endpoint [([12,3,3,2],-900),([14,2,2,2],315),([14,3,3],-270)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x673792x699050,fact5x696320x699050,fact5x598016x699050,by simp⟩

theorem fact5x950272x699050 : directEndpoint [16,2,1,1] [2,2,2,2,2,2,2,2,2,2] = (-45 : ℤ) := by
  decide +kernel

theorem fact5x688128x699050 : directEndpoint [16,2,2] [2,2,2,2,2,2,2,2,2,2] = (80 : ℤ) := by
  decide +kernel

theorem fact5x2785280x2796202 : directEndpoint [16,2,2,2] [2,2,2,2,2,2,2,2,2,2,2] = (440 : ℤ) := by
  refine certified_endpoint [([14,2,2,2],315),([16,2,1,1],-45),([16,2,2],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x696320x699050,fact5x950272x699050,fact5x688128x699050,by simp⟩

theorem fact5x819200x699050 : directEndpoint [16,3,1] [2,2,2,2,2,2,2,2,2,2] = (-35 : ℤ) := by
  decide +kernel

theorem fact5x2392064x2796202 : directEndpoint [16,3,3] [2,2,2,2,2,2,2,2,2,2,2] = (-385 : ℤ) := by
  refine certified_endpoint [([14,3,3],-270),([16,2,2],80),([16,3,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x598016x699050,fact5x688128x699050,fact5x819200x699050,by simp⟩

theorem fact5x10780672x11184810 : directEndpoint [16,3,3,2] [2,2,2,2,2,2,2,2,2,2,2,2] = (-2310 : ℤ) := by
  refine certified_endpoint [([14,3,3,2],-1485),([16,2,2,2],440),([16,3,3],-385)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2695168x2796202,fact5x2785280x2796202,fact5x2392064x2796202,by simp⟩

theorem fact5x3801088x2796202 : directEndpoint [18,2,1,1] [2,2,2,2,2,2,2,2,2,2,2] = (-55 : ℤ) := by
  decide +kernel

theorem fact5x917504x699050 : directEndpoint [18,1,1] [2,2,2,2,2,2,2,2,2,2] = (-9 : ℤ) := by
  decide +kernel

theorem fact5x655360x699050 : directEndpoint [18,2] [2,2,2,2,2,2,2,2,2,2] = (10 : ℤ) := by
  decide +kernel

theorem fact5x2752512x2796202 : directEndpoint [18,2,2] [2,2,2,2,2,2,2,2,2,2,2] = (99 : ℤ) := by
  refine certified_endpoint [([16,2,2],80),([18,1,1],-9),([18,2],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x688128x699050,fact5x917504x699050,fact5x655360x699050,by simp⟩

theorem fact5x11141120x11184810 : directEndpoint [18,2,2,2] [2,2,2,2,2,2,2,2,2,2,2,2] = (594 : ℤ) := by
  refine certified_endpoint [([16,2,2,2],440),([18,2,1,1],-55),([18,2,2],99)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2785280x2796202,fact5x3801088x2796202,fact5x2752512x2796202,by simp⟩

theorem fact5x3276800x2796202 : directEndpoint [18,3,1] [2,2,2,2,2,2,2,2,2,2,2] = (-44 : ℤ) := by
  decide +kernel

theorem fact5x9568256x11184810 : directEndpoint [18,3,3] [2,2,2,2,2,2,2,2,2,2,2,2] = (-528 : ℤ) := by
  refine certified_endpoint [([16,3,3],-385),([18,2,2],99),([18,3,1],-44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2392064x2796202,fact5x2752512x2796202,fact5x3276800x2796202,by simp⟩

theorem fact5x43122688x44739242 : directEndpoint [18,3,3,2] [2,2,2,2,2,2,2,2,2,2,2,2,2] = (-3432 : ℤ) := by
  refine certified_endpoint [([16,3,3,2],-2310),([18,2,2,2],594),([18,3,3],-528)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x10780672x11184810,fact5x11141120x11184810,fact5x9568256x11184810,by simp⟩

private theorem ready45 : reuseEndpoint [(([18,3,3,2],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),-1672),(([18,3,3,2],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),-904),(([18,3,3,2],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),-2376),(([18,3,3,2],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),1112),(([18,3,3,2],[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]),5048),(([18,3,3,2],[2,2,2,2,2,2,2,2,2,2,2,2,2]),-3432)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x43122688x65710762,fact5x43122688x66759338,fact5x43122688x61516458,fact5x43122688x67021482,fact5x43122688x67087018,fact5x43122688x44739242,by simp⟩

theorem fact5x9360x16042 : directEndpoint [5,3,3,3] [2,2,2,2,2,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem fact5x12864x16042 : directEndpoint [7,3,3,1] [2,2,2,2,2,1,1,1,1] = (-57 : ℤ) := by
  decide +kernel

theorem fact5x37440x64170 : directEndpoint [7,3,3,3] [2,2,2,2,2,2,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([5,3,3,3],-35),([7,3,2,2],52),([7,3,3,1],-57)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x9360x16042,fact5x10816x16042,fact5x12864x16042,by simp⟩

theorem fact5x13568x16042 : directEndpoint [9,2,2,1] [2,2,2,2,2,1,1,1,1] = (26 : ℤ) := by
  decide +kernel

theorem fact5x14592x16042 : directEndpoint [9,3,1,1] [2,2,2,2,2,1,1,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem fact5x51456x64170 : directEndpoint [9,3,3,1] [2,2,2,2,2,2,1,1,1,1] = (-128 : ℤ) := by
  refine certified_endpoint [([7,3,3,1],-57),([9,2,2,1],26),([9,3,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x12864x16042,fact5x13568x16042,fact5x14592x16042,by simp⟩

theorem fact5x149760x256682 : directEndpoint [9,3,3,3] [2,2,2,2,2,2,2,1,1,1,1] = (-392 : ℤ) := by
  refine certified_endpoint [([7,3,3,3],-144),([9,3,2,2],120),([9,3,3,1],-128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x37440x64170,fact5x43264x64170,fact5x51456x64170,by simp⟩

theorem fact5x54272x64170 : directEndpoint [11,2,2,1] [2,2,2,2,2,2,1,1,1,1] = (40 : ℤ) := by
  decide +kernel

theorem fact5x205824x256682 : directEndpoint [11,3,3,1] [2,2,2,2,2,2,2,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([9,3,3,1],-128),([11,2,2,1],40),([11,3,1,1],-72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x51456x64170,fact5x54272x64170,fact5x58368x64170,by simp⟩

theorem fact5x599040x1026730 : directEndpoint [11,3,3,3] [2,2,2,2,2,2,2,2,1,1,1,1] = (-860 : ℤ) := by
  refine certified_endpoint [([9,3,3,3],-392),([11,3,2,2],228),([11,3,3,1],-240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x149760x256682,fact5x173056x256682,fact5x205824x256682,by simp⟩

theorem fact5x217088x256682 : directEndpoint [13,2,2,1] [2,2,2,2,2,2,2,1,1,1,1] = (57 : ℤ) := by
  decide +kernel

theorem fact5x823296x1026730 : directEndpoint [13,3,3,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-402 : ℤ) := by
  refine certified_endpoint [([11,3,3,1],-240),([13,2,2,1],57),([13,3,1,1],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x205824x256682,fact5x217088x256682,fact5x233472x256682,by simp⟩

theorem fact5x2396160x4106922 : directEndpoint [13,3,3,3] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-1647 : ℤ) := by
  refine certified_endpoint [([11,3,3,3],-860),([13,3,2,2],385),([13,3,3,1],-402)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x599040x1026730,fact5x692224x1026730,fact5x823296x1026730,by simp⟩

theorem fact5x868352x1026730 : directEndpoint [15,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (77 : ℤ) := by
  refine certified_endpoint [([13,2,2,1],57),([15,1,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x217088x256682,fact5x245760x256682,by simp⟩

theorem fact5x3293184x4106922 : directEndpoint [15,3,3,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-623 : ℤ) := by
  refine certified_endpoint [([13,3,3,1],-402),([15,2,2,1],77),([15,3,1,1],-144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x823296x1026730,fact5x868352x1026730,fact5x933888x1026730,by simp⟩

theorem fact5x9584640x16427690 : directEndpoint [15,3,3,3] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-2870 : ℤ) := by
  refine certified_endpoint [([13,3,3,3],-1647),([15,3,2,2],600),([15,3,3,1],-623)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2396160x4106922,fact5x2768896x4106922,fact5x3293184x4106922,by simp⟩

theorem fact5x3473408x4106922 : directEndpoint [17,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (100 : ℤ) := by
  refine certified_endpoint [([15,2,2,1],77),([17,1,1,1],-23)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x868352x1026730,fact5x983040x1026730,by simp⟩

theorem fact5x13172736x16427690 : directEndpoint [17,3,3,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-912 : ℤ) := by
  refine certified_endpoint [([15,3,3,1],-623),([17,2,2,1],100),([17,3,1,1],-189)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x3293184x4106922,fact5x3473408x4106922,fact5x3735552x4106922,by simp⟩

theorem fact5x38338560x65710762 : directEndpoint [17,3,3,3] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-4664 : ℤ) := by
  refine certified_endpoint [([15,3,3,3],-2870),([17,3,2,2],882),([17,3,3,1],-912)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x9584640x16427690,fact5x11075584x16427690,fact5x13172736x16427690,by simp⟩

theorem fact5x9360x16298 : directEndpoint [5,3,3,3] [2,2,2,2,1,1,1,1,1,1] = (-17 : ℤ) := by
  decide +kernel

theorem fact5x10816x16298 : directEndpoint [7,3,2,2] [2,2,2,2,1,1,1,1,1,1] = (76 : ℤ) := by
  decide +kernel

theorem fact5x12864x16298 : directEndpoint [7,3,3,1] [2,2,2,2,1,1,1,1,1,1] = (3 : ℤ) := by
  decide +kernel

theorem fact5x37440x65194 : directEndpoint [7,3,3,3] [2,2,2,2,2,1,1,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([5,3,3,3],-17),([7,3,2,2],76),([7,3,3,1],3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x9360x16298,fact5x10816x16298,fact5x12864x16298,by simp⟩

theorem fact5x43264x65194 : directEndpoint [9,3,2,2] [2,2,2,2,2,1,1,1,1,1,1] = (170 : ℤ) := by
  decide +kernel

theorem fact5x13568x16298 : directEndpoint [9,2,2,1] [2,2,2,2,1,1,1,1,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem fact5x14592x16298 : directEndpoint [9,3,1,1] [2,2,2,2,1,1,1,1,1,1] = (-49 : ℤ) := by
  decide +kernel

theorem fact5x51456x65194 : directEndpoint [9,3,3,1] [2,2,2,2,2,1,1,1,1,1,1] = (-36 : ℤ) := by
  refine certified_endpoint [([7,3,3,1],3),([9,2,2,1],-10),([9,3,1,1],-49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x12864x16298,fact5x13568x16298,fact5x14592x16298,by simp⟩

theorem fact5x149760x260778 : directEndpoint [9,3,3,3] [2,2,2,2,2,2,1,1,1,1,1,1] = (-296 : ℤ) := by
  refine certified_endpoint [([7,3,3,3],-90),([9,3,2,2],170),([9,3,3,1],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x37440x65194,fact5x43264x65194,fact5x51456x65194,by simp⟩

theorem fact5x58368x65194 : directEndpoint [11,3,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-84 : ℤ) := by
  decide +kernel

theorem fact5x41984x65194 : directEndpoint [11,3,2] [2,2,2,2,2,1,1,1,1,1,1] = (70 : ℤ) := by
  decide +kernel

theorem fact5x173056x260778 : directEndpoint [11,3,2,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (324 : ℤ) := by
  refine certified_endpoint [([9,3,2,2],170),([11,3,1,1],-84),([11,3,2],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x43264x65194,fact5x58368x65194,fact5x41984x65194,by simp⟩

theorem fact5x54272x65194 : directEndpoint [11,2,2,1] [2,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact5x205824x260778 : directEndpoint [11,3,3,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([9,3,3,1],-36),([11,2,2,1],0),([11,3,1,1],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x51456x65194,fact5x54272x65194,fact5x58368x65194,by simp⟩

theorem fact5x599040x1043114 : directEndpoint [11,3,3,3] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-740 : ℤ) := by
  refine certified_endpoint [([9,3,3,3],-296),([11,3,2,2],324),([11,3,3,1],-120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x149760x260778,fact5x173056x260778,fact5x205824x260778,by simp⟩

theorem fact5x61440x65194 : directEndpoint [13,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem fact5x36864x65194 : directEndpoint [13,3] [2,2,2,2,2,1,1,1,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem fact5x233472x260778 : directEndpoint [13,3,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-129 : ℤ) := by
  refine certified_endpoint [([11,3,1,1],-84),([13,1,1,1],-15),([13,3],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x58368x65194,fact5x61440x65194,fact5x36864x65194,by simp⟩

theorem fact5x167936x260778 : directEndpoint [13,3,2] [2,2,2,2,2,2,1,1,1,1,1,1] = (100 : ℤ) := by
  decide +kernel

theorem fact5x692224x1043114 : directEndpoint [13,3,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (553 : ℤ) := by
  refine certified_endpoint [([11,3,2,2],324),([13,3,1,1],-129),([13,3,2],100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x173056x260778,fact5x233472x260778,fact5x167936x260778,by simp⟩

theorem fact5x217088x260778 : directEndpoint [13,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem fact5x823296x1043114 : directEndpoint [13,3,3,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-264 : ℤ) := by
  refine certified_endpoint [([11,3,3,1],-120),([13,2,2,1],15),([13,3,1,1],-129)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x205824x260778,fact5x217088x260778,fact5x233472x260778,by simp⟩

theorem fact5x2396160x4172458 : directEndpoint [13,3,3,3] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1557 : ℤ) := by
  refine certified_endpoint [([11,3,3,3],-740),([13,3,2,2],553),([13,3,3,1],-264)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x599040x1043114,fact5x692224x1043114,fact5x823296x1043114,by simp⟩

theorem fact5x245760x260778 : directEndpoint [15,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact5x147456x260778 : directEndpoint [15,3] [2,2,2,2,2,2,1,1,1,1,1,1] = (35 : ℤ) := by
  decide +kernel

theorem fact5x933888x1043114 : directEndpoint [15,3,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-184 : ℤ) := by
  refine certified_endpoint [([13,3,1,1],-129),([15,1,1,1],-20),([15,3],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x233472x260778,fact5x245760x260778,fact5x147456x260778,by simp⟩

theorem fact5x671744x1043114 : directEndpoint [15,3,2] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (135 : ℤ) := by
  decide +kernel

theorem fact5x2768896x4172458 : directEndpoint [15,3,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (872 : ℤ) := by
  refine certified_endpoint [([13,3,2,2],553),([15,3,1,1],-184),([15,3,2],135)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x692224x1043114,fact5x933888x1043114,fact5x671744x1043114,by simp⟩

theorem fact5x868352x1043114 : directEndpoint [15,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (35 : ℤ) := by
  refine certified_endpoint [([13,2,2,1],15),([15,1,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x217088x260778,fact5x245760x260778,by simp⟩

theorem fact5x3293184x4172458 : directEndpoint [15,3,3,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-483 : ℤ) := by
  refine certified_endpoint [([13,3,3,1],-264),([15,2,2,1],35),([15,3,1,1],-184)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x823296x1043114,fact5x868352x1043114,fact5x933888x1043114,by simp⟩

theorem fact5x9584640x16689834 : directEndpoint [15,3,3,3] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-2912 : ℤ) := by
  refine certified_endpoint [([13,3,3,3],-1557),([15,3,2,2],872),([15,3,3,1],-483)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2396160x4172458,fact5x2768896x4172458,fact5x3293184x4172458,by simp⟩

theorem fact5x983040x1043114 : directEndpoint [17,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-25 : ℤ) := by
  decide +kernel

theorem fact5x589824x1043114 : directEndpoint [17,3] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (40 : ℤ) := by
  decide +kernel

theorem fact5x3735552x4172458 : directEndpoint [17,3,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-249 : ℤ) := by
  refine certified_endpoint [([15,3,1,1],-184),([17,1,1,1],-25),([17,3],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x933888x1043114,fact5x983040x1043114,fact5x589824x1043114,by simp⟩

theorem fact5x2686976x4172458 : directEndpoint [17,3,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (175 : ℤ) := by
  decide +kernel

theorem fact5x11075584x16689834 : directEndpoint [17,3,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (1296 : ℤ) := by
  refine certified_endpoint [([15,3,2,2],872),([17,3,1,1],-249),([17,3,2],175)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2768896x4172458,fact5x3735552x4172458,fact5x2686976x4172458,by simp⟩

theorem fact5x3473408x4172458 : directEndpoint [17,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([15,2,2,1],35),([17,1,1,1],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x868352x1043114,fact5x983040x1043114,by simp⟩

theorem fact5x13172736x16689834 : directEndpoint [17,3,3,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-792 : ℤ) := by
  refine certified_endpoint [([15,3,3,1],-483),([17,2,2,1],60),([17,3,1,1],-249)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x3293184x4172458,fact5x3473408x4172458,fact5x3735552x4172458,by simp⟩

theorem fact5x38338560x66759338 : directEndpoint [17,3,3,3] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-5000 : ℤ) := by
  refine certified_endpoint [([15,3,3,3],-2912),([17,3,2,2],1296),([17,3,3,1],-792)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x9584640x16689834,fact5x11075584x16689834,fact5x13172736x16689834,by simp⟩

theorem fact5x9360x15018 : directEndpoint [5,3,3,3] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem fact5x10816x15018 : directEndpoint [7,3,2,2] [2,2,2,2,2,2,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact5x12864x15018 : directEndpoint [7,3,3,1] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem fact5x37440x60074 : directEndpoint [7,3,3,3] [2,2,2,2,2,2,2,1,1] = (-126 : ℤ) := by
  refine certified_endpoint [([5,3,3,3],-45),([7,3,2,2],36),([7,3,3,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x9360x15018,fact5x10816x15018,fact5x12864x15018,by simp⟩

theorem fact5x43264x60074 : directEndpoint [9,3,2,2] [2,2,2,2,2,2,2,1,1] = (70 : ℤ) := by
  decide +kernel

theorem fact5x13568x15018 : directEndpoint [9,2,2,1] [2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact5x14592x15018 : directEndpoint [9,3,1,1] [2,2,2,2,2,2,1,1] = (-25 : ℤ) := by
  decide +kernel

theorem fact5x51456x60074 : directEndpoint [9,3,3,1] [2,2,2,2,2,2,2,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([7,3,3,1],-45),([9,2,2,1],14),([9,3,1,1],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x12864x15018,fact5x13568x15018,fact5x14592x15018,by simp⟩

theorem fact5x149760x240298 : directEndpoint [9,3,3,3] [2,2,2,2,2,2,2,2,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([7,3,3,3],-126),([9,3,2,2],70),([9,3,3,1],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x37440x60074,fact5x43264x60074,fact5x51456x60074,by simp⟩

theorem fact5x58368x60074 : directEndpoint [11,3,1,1] [2,2,2,2,2,2,2,1,1] = (-36 : ℤ) := by
  decide +kernel

theorem fact5x41984x60074 : directEndpoint [11,3,2] [2,2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact5x173056x240298 : directEndpoint [11,3,2,2] [2,2,2,2,2,2,2,2,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([9,3,2,2],70),([11,3,1,1],-36),([11,3,2],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x43264x60074,fact5x58368x60074,fact5x41984x60074,by simp⟩

theorem fact5x54272x60074 : directEndpoint [11,2,2,1] [2,2,2,2,2,2,2,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact5x205824x240298 : directEndpoint [11,3,3,1] [2,2,2,2,2,2,2,2,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([9,3,3,1],-84),([11,2,2,1],20),([11,3,1,1],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x51456x60074,fact5x54272x60074,fact5x58368x60074,by simp⟩

theorem fact5x599040x961194 : directEndpoint [11,3,3,3] [2,2,2,2,2,2,2,2,2,1,1] = (-540 : ℤ) := by
  refine certified_endpoint [([9,3,3,3],-280),([11,3,2,2],120),([11,3,3,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x149760x240298,fact5x173056x240298,fact5x205824x240298,by simp⟩

theorem fact5x61440x60074 : directEndpoint [13,1,1,1] [2,2,2,2,2,2,2,1,1] = (-7 : ℤ) := by
  decide +kernel

theorem fact5x36864x60074 : directEndpoint [13,3] [2,2,2,2,2,2,2,1,1] = (6 : ℤ) := by
  decide +kernel

theorem fact5x233472x240298 : directEndpoint [13,3,1,1] [2,2,2,2,2,2,2,2,1,1] = (-49 : ℤ) := by
  refine certified_endpoint [([11,3,1,1],-36),([13,1,1,1],-7),([13,3],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x58368x60074,fact5x61440x60074,fact5x36864x60074,by simp⟩

theorem fact5x167936x240298 : directEndpoint [13,3,2] [2,2,2,2,2,2,2,2,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact5x692224x961194 : directEndpoint [13,3,2,2] [2,2,2,2,2,2,2,2,2,1,1] = (189 : ℤ) := by
  refine certified_endpoint [([11,3,2,2],120),([13,3,1,1],-49),([13,3,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x173056x240298,fact5x233472x240298,fact5x167936x240298,by simp⟩

theorem fact5x217088x240298 : directEndpoint [13,2,2,1] [2,2,2,2,2,2,2,2,1,1] = (27 : ℤ) := by
  decide +kernel

theorem fact5x823296x961194 : directEndpoint [13,3,3,1] [2,2,2,2,2,2,2,2,2,1,1] = (-216 : ℤ) := by
  refine certified_endpoint [([11,3,3,1],-140),([13,2,2,1],27),([13,3,1,1],-49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x205824x240298,fact5x217088x240298,fact5x233472x240298,by simp⟩

theorem fact5x2396160x3844778 : directEndpoint [13,3,3,3] [2,2,2,2,2,2,2,2,2,2,1,1] = (-945 : ℤ) := by
  refine certified_endpoint [([11,3,3,3],-540),([13,3,2,2],189),([13,3,3,1],-216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x599040x961194,fact5x692224x961194,fact5x823296x961194,by simp⟩

theorem fact5x245760x240298 : directEndpoint [15,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (-8 : ℤ) := by
  decide +kernel

theorem fact5x147456x240298 : directEndpoint [15,3] [2,2,2,2,2,2,2,2,1,1] = (7 : ℤ) := by
  decide +kernel

theorem fact5x933888x961194 : directEndpoint [15,3,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-64 : ℤ) := by
  refine certified_endpoint [([13,3,1,1],-49),([15,1,1,1],-8),([15,3],7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x233472x240298,fact5x245760x240298,fact5x147456x240298,by simp⟩

theorem fact5x671744x961194 : directEndpoint [15,3,2] [2,2,2,2,2,2,2,2,2,1,1] = (27 : ℤ) := by
  decide +kernel

theorem fact5x2768896x3844778 : directEndpoint [15,3,2,2] [2,2,2,2,2,2,2,2,2,2,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([13,3,2,2],189),([15,3,1,1],-64),([15,3,2],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x692224x961194,fact5x933888x961194,fact5x671744x961194,by simp⟩

theorem fact5x868352x961194 : directEndpoint [15,2,2,1] [2,2,2,2,2,2,2,2,2,1,1] = (35 : ℤ) := by
  refine certified_endpoint [([13,2,2,1],27),([15,1,1,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x217088x240298,fact5x245760x240298,by simp⟩

theorem fact5x3293184x3844778 : directEndpoint [15,3,3,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-315 : ℤ) := by
  refine certified_endpoint [([13,3,3,1],-216),([15,2,2,1],35),([15,3,1,1],-64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x823296x961194,fact5x868352x961194,fact5x933888x961194,by simp⟩

theorem fact5x9584640x15379114 : directEndpoint [15,3,3,3] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-1540 : ℤ) := by
  refine certified_endpoint [([13,3,3,3],-945),([15,3,2,2],280),([15,3,3,1],-315)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2396160x3844778,fact5x2768896x3844778,fact5x3293184x3844778,by simp⟩

theorem fact5x983040x961194 : directEndpoint [17,1,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-9 : ℤ) := by
  decide +kernel

theorem fact5x589824x961194 : directEndpoint [17,3] [2,2,2,2,2,2,2,2,2,1,1] = (8 : ℤ) := by
  decide +kernel

theorem fact5x3735552x3844778 : directEndpoint [17,3,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-81 : ℤ) := by
  refine certified_endpoint [([15,3,1,1],-64),([17,1,1,1],-9),([17,3],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x933888x961194,fact5x983040x961194,fact5x589824x961194,by simp⟩

theorem fact5x2686976x3844778 : directEndpoint [17,3,2] [2,2,2,2,2,2,2,2,2,2,1,1] = (35 : ℤ) := by
  decide +kernel

theorem fact5x11075584x15379114 : directEndpoint [17,3,2,2] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (396 : ℤ) := by
  refine certified_endpoint [([15,3,2,2],280),([17,3,1,1],-81),([17,3,2],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2768896x3844778,fact5x3735552x3844778,fact5x2686976x3844778,by simp⟩

theorem fact5x3473408x3844778 : directEndpoint [17,2,2,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (44 : ℤ) := by
  refine certified_endpoint [([15,2,2,1],35),([17,1,1,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x868352x961194,fact5x983040x961194,by simp⟩

theorem fact5x13172736x15379114 : directEndpoint [17,3,3,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-440 : ℤ) := by
  refine certified_endpoint [([15,3,3,1],-315),([17,2,2,1],44),([17,3,1,1],-81)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x3293184x3844778,fact5x3473408x3844778,fact5x3735552x3844778,by simp⟩

theorem fact5x38338560x61516458 : directEndpoint [17,3,3,3] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (-2376 : ℤ) := by
  refine certified_endpoint [([15,3,3,3],-1540),([17,3,2,2],396),([17,3,3,1],-440)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x9584640x15379114,fact5x11075584x15379114,fact5x13172736x15379114,by simp⟩

theorem fact5x9360x16362 : directEndpoint [5,3,3,3] [2,2,2,1,1,1,1,1,1,1,1] = (49 : ℤ) := by
  decide +kernel

theorem fact5x10816x16362 : directEndpoint [7,3,2,2] [2,2,2,1,1,1,1,1,1,1,1] = (28 : ℤ) := by
  decide +kernel

theorem fact5x12864x16362 : directEndpoint [7,3,3,1] [2,2,2,1,1,1,1,1,1,1,1] = (63 : ℤ) := by
  decide +kernel

theorem fact5x37440x65450 : directEndpoint [7,3,3,3] [2,2,2,2,1,1,1,1,1,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([5,3,3,3],49),([7,3,2,2],28),([7,3,3,1],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x9360x16362,fact5x10816x16362,fact5x12864x16362,by simp⟩

theorem fact5x43264x65450 : directEndpoint [9,3,2,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (140 : ℤ) := by
  decide +kernel

theorem fact5x13568x16362 : directEndpoint [9,2,2,1] [2,2,2,1,1,1,1,1,1,1,1] = (-14 : ℤ) := by
  decide +kernel

theorem fact5x14592x16362 : directEndpoint [9,3,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (35 : ℤ) := by
  decide +kernel

theorem fact5x51456x65450 : directEndpoint [9,3,3,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([7,3,3,1],63),([9,2,2,1],-14),([9,3,1,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x12864x16362,fact5x13568x16362,fact5x14592x16362,by simp⟩

theorem fact5x149760x261802 : directEndpoint [9,3,3,3] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([7,3,3,3],84),([9,3,2,2],140),([9,3,3,1],112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x37440x65450,fact5x43264x65450,fact5x51456x65450,by simp⟩

theorem fact5x58368x65450 : directEndpoint [11,3,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact5x41984x65450 : directEndpoint [11,3,2] [2,2,2,2,1,1,1,1,1,1,1,1] = (196 : ℤ) := by
  decide +kernel

theorem fact5x173056x261802 : directEndpoint [11,3,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (336 : ℤ) := by
  refine certified_endpoint [([9,3,2,2],140),([11,3,1,1],0),([11,3,2],196)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x43264x65450,fact5x58368x65450,fact5x41984x65450,by simp⟩

theorem fact5x54272x65450 : directEndpoint [11,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  decide +kernel

theorem fact5x205824x261802 : directEndpoint [11,3,3,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([9,3,3,1],112),([11,2,2,1],-28),([11,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x51456x65450,fact5x54272x65450,fact5x58368x65450,by simp⟩

theorem fact5x599040x1047210 : directEndpoint [11,3,3,3] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([9,3,3,3],56),([11,3,2,2],336),([11,3,3,1],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x149760x261802,fact5x173056x261802,fact5x205824x261802,by simp⟩

theorem fact5x61440x65450 : directEndpoint [13,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (7 : ℤ) := by
  decide +kernel

theorem fact5x36864x65450 : directEndpoint [13,3] [2,2,2,2,1,1,1,1,1,1,1,1] = (56 : ℤ) := by
  decide +kernel

theorem fact5x233472x261802 : directEndpoint [13,3,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-49 : ℤ) := by
  refine certified_endpoint [([11,3,1,1],0),([13,1,1,1],7),([13,3],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x58368x65450,fact5x61440x65450,fact5x36864x65450,by simp⟩

theorem fact5x167936x261802 : directEndpoint [13,3,2] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  decide +kernel

theorem fact5x692224x1047210 : directEndpoint [13,3,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (637 : ℤ) := by
  refine certified_endpoint [([11,3,2,2],336),([13,3,1,1],-49),([13,3,2],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x173056x261802,fact5x233472x261802,fact5x167936x261802,by simp⟩

theorem fact5x217088x261802 : directEndpoint [13,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem fact5x823296x1047210 : directEndpoint [13,3,3,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([11,3,3,1],140),([13,2,2,1],-35),([13,3,1,1],-49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x205824x261802,fact5x217088x261802,fact5x233472x261802,by simp⟩

theorem fact5x2396160x4188842 : directEndpoint [13,3,3,3] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-651 : ℤ) := by
  refine certified_endpoint [([11,3,3,3],-140),([13,3,2,2],637),([13,3,3,1],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x599040x1047210,fact5x692224x1047210,fact5x823296x1047210,by simp⟩

theorem fact5x245760x261802 : directEndpoint [15,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact5x147456x261802 : directEndpoint [15,3] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (63 : ℤ) := by
  decide +kernel

theorem fact5x933888x1047210 : directEndpoint [15,3,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  refine certified_endpoint [([13,3,1,1],-49),([15,1,1,1],0),([15,3],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x233472x261802,fact5x245760x261802,fact5x147456x261802,by simp⟩

theorem fact5x671744x1047210 : directEndpoint [15,3,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (315 : ℤ) := by
  decide +kernel

theorem fact5x2768896x4188842 : directEndpoint [15,3,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1064 : ℤ) := by
  refine certified_endpoint [([13,3,2,2],637),([15,3,1,1],-112),([15,3,2],315)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x692224x1047210,fact5x933888x1047210,fact5x671744x1047210,by simp⟩

theorem fact5x868352x1047210 : directEndpoint [15,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  refine certified_endpoint [([13,2,2,1],-35),([15,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x217088x261802,fact5x245760x261802,by simp⟩

theorem fact5x3293184x4188842 : directEndpoint [15,3,3,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (49 : ℤ) := by
  refine certified_endpoint [([13,3,3,1],126),([15,2,2,1],-35),([15,3,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x823296x1047210,fact5x868352x1047210,fact5x933888x1047210,by simp⟩

theorem fact5x9584640x16755370 : directEndpoint [15,3,3,3] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1666 : ℤ) := by
  refine certified_endpoint [([13,3,3,3],-651),([15,3,2,2],1064),([15,3,3,1],49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2396160x4188842,fact5x2768896x4188842,fact5x3293184x4188842,by simp⟩

theorem fact5x983040x1047210 : directEndpoint [17,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-7 : ℤ) := by
  decide +kernel

theorem fact5x589824x1047210 : directEndpoint [17,3] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (70 : ℤ) := by
  decide +kernel

theorem fact5x3735552x4188842 : directEndpoint [17,3,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-189 : ℤ) := by
  refine certified_endpoint [([15,3,1,1],-112),([17,1,1,1],-7),([17,3],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x933888x1047210,fact5x983040x1047210,fact5x589824x1047210,by simp⟩

theorem fact5x2686976x4188842 : directEndpoint [17,3,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (385 : ℤ) := by
  decide +kernel

theorem fact5x11075584x16755370 : directEndpoint [17,3,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1638 : ℤ) := by
  refine certified_endpoint [([15,3,2,2],1064),([17,3,1,1],-189),([17,3,2],385)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x2768896x4188842,fact5x3735552x4188842,fact5x2686976x4188842,by simp⟩

theorem fact5x3473408x4188842 : directEndpoint [17,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([15,2,2,1],-35),([17,1,1,1],-7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x868352x1047210,fact5x983040x1047210,by simp⟩

theorem fact5x13172736x16755370 : directEndpoint [17,3,3,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  refine certified_endpoint [([15,3,3,1],49),([17,2,2,1],-28),([17,3,1,1],-189)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x3293184x4188842,fact5x3473408x4188842,fact5x3735552x4188842,by simp⟩

theorem fact5x38338560x67021482 : directEndpoint [17,3,3,3] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-3416 : ℤ) := by
  refine certified_endpoint [([15,3,3,3],-1666),([17,3,2,2],1638),([17,3,3,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x9584640x16755370,fact5x11075584x16755370,fact5x13172736x16755370,by simp⟩

private theorem ready47 : reuseEndpoint [(([17,3,3,3],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),-4664),(([17,3,3,3],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),-5000),(([17,3,3,3],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),-2376),(([17,3,3,3],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),-3416)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact5x38338560x65710762,fact5x38338560x66759338,fact5x38338560x61516458,fact5x38338560x67021482,by simp⟩
def rows42 : List (List ℕ) := [[4,3,3,3,2,2,2,2,2,2,1],[4,3,3,3,3,1,1,1,1,1,1,1,1,1,1],[4,3,3,3,3,2,1,1,1,1,1,1,1,1],[4,3,3,3,3,2,2,1,1,1,1,1,1],[4,3,3,3,3,2,2,2,1,1,1,1],[4,3,3,3,3,2,2,2,2,1,1],[4,3,3,3,3,2,2,2,2,2],[4,3,3,3,3,3,1,1,1,1,1,1,1],[4,3,3,3,3,3,2,1,1,1,1,1],[4,3,3,3,3,3,2,2,1,1,1],[4,3,3,3,3,3,2,2,2,1],[4,3,3,3,3,3,3,1,1,1,1],[4,3,3,3,3,3,3,2,1,1],[4,3,3,3,3,3,3,2,2],[4,3,3,3,3,3,3,3,1]]
theorem src42 : rows42.all sourceCheck = true := by decide +kernel
theorem norm42 : (rows42.map (sourceTerm 26 X)).sum = (2219268732659512934400000 : ℤ) := by decide +kernel
theorem pos42 : (rows42.map (finiteEnergyTerm 26 X true)).sum = (623192516957998612554209280000 : ℤ) := by decide +kernel
theorem neg42 : (rows42.map (finiteEnergyTerm 26 X false)).sum = (619956085200647147010938880000 : ℤ) := by decide +kernel
theorem trg42 : rows42.all targetCheck = true := by decide +kernel

def rows43 : List (List ℕ) := [[4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src43 : rows43.all sourceCheck = true := by decide +kernel
theorem norm43 : (rows43.map (sourceTerm 26 X)).sum = (409706512254937497600000 : ℤ) := by decide +kernel
theorem pos43 : (rows43.map (finiteEnergyTerm 26 X true)).sum = (85274219714413153336954729854566400000 : ℤ) := by decide +kernel
theorem neg43 : (rows43.map (finiteEnergyTerm 26 X false)).sum = (85274200778499240375312280778342400000 : ℤ) := by decide +kernel
theorem trg43 : rows43.all targetCheck = true := by decide +kernel

def rows44 : List (List ℕ) := [[4,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[4,4,2,2,2,2,2,1,1,1,1,1,1,1,1]]
theorem src44 : rows44.all sourceCheck = true := by decide +kernel
theorem norm44 : (rows44.map (sourceTerm 26 X)).sum = (785523985713006059520000 : ℤ) := by decide +kernel
theorem pos44 : (rows44.map (finiteEnergyTerm 26 X true)).sum = (13081800031784764629482014801920000 : ℤ) := by decide +kernel
theorem neg44 : (rows44.map (finiteEnergyTerm 26 X false)).sum = (13045494495687324344301665157120000 : ℤ) := by decide +kernel
theorem trg44 : rows44.all targetCheck = true := by
  unfold targetCheck
  rw [←ready44]
  decide +kernel

def rows45 : List (List ℕ) := [[4,4,2,2,2,2,2,2,1,1,1,1,1,1],[4,4,2,2,2,2,2,2,2,1,1,1,1],[4,4,2,2,2,2,2,2,2,2,1,1],[4,4,2,2,2,2,2,2,2,2,2],[4,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,2,2,2,1,1,1,1,1,1,1,1,1],[4,4,3,2,2,2,2,1,1,1,1,1,1,1],[4,4,3,2,2,2,2,2,1,1,1,1,1],[4,4,3,2,2,2,2,2,2,1,1,1],[4,4,3,2,2,2,2,2,2,2,1]]
theorem src45 : rows45.all sourceCheck = true := by
  simp only [rows45,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass66933896,by decide +kernel,pass64312456,by decide +kernel⟩
theorem norm45 : (rows45.map (sourceTerm 26 X)).sum = (847131993181762928640000 : ℤ) := by decide +kernel
theorem pos45 : (rows45.map (finiteEnergyTerm 26 X true)).sum = (4784836253156561141640852111360000 : ℤ) := by decide +kernel
theorem neg45 : (rows45.map (finiteEnergyTerm 26 X false)).sum = (4790618672476066316784910172160000 : ℤ) := by decide +kernel
theorem trg45 : rows45.all targetCheck = true := by
  unfold targetCheck
  rw [←ready45]
  decide +kernel

def rows46 : List (List ℕ) := [[4,4,3,3,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,3,3,2,1,1,1,1,1,1,1,1,1,1],[4,4,3,3,2,2,1,1,1,1,1,1,1,1],[4,4,3,3,2,2,2,1,1,1,1,1,1],[4,4,3,3,2,2,2,2,1,1,1,1],[4,4,3,3,2,2,2,2,2,1,1],[4,4,3,3,2,2,2,2,2,2],[4,4,3,3,3,1,1,1,1,1,1,1,1,1],[4,4,3,3,3,2,1,1,1,1,1,1,1],[4,4,3,3,3,2,2,1,1,1,1,1],[4,4,3,3,3,2,2,2,1,1,1],[4,4,3,3,3,2,2,2,2,1],[4,4,3,3,3,3,1,1,1,1,1,1],[4,4,3,3,3,3,2,1,1,1,1],[4,4,3,3,3,3,2,2,1,1],[4,4,3,3,3,3,2,2,2]]
theorem src46 : rows46.all sourceCheck = true := by decide +kernel
theorem norm46 : (rows46.map (sourceTerm 26 X)).sum = (1900231171562266583040000 : ℤ) := by decide +kernel
theorem pos46 : (rows46.map (finiteEnergyTerm 26 X true)).sum = (193189989475857130493617520640000 : ℤ) := by decide +kernel
theorem neg46 : (rows46.map (finiteEnergyTerm 26 X false)).sum = (192758932453224887816611184640000 : ℤ) := by decide +kernel
theorem trg46 : rows46.all targetCheck = true := by decide +kernel

def rows47 : List (List ℕ) := [[4,4,3,3,3,3,3,1,1,1],[4,4,3,3,3,3,3,2,1],[4,4,3,3,3,3,3,3],[4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,4,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,4,2,2,1,1,1,1,1,1,1,1,1,1],[4,4,4,2,2,2,1,1,1,1,1,1,1,1],[4,4,4,2,2,2,2,1,1,1,1,1,1],[4,4,4,2,2,2,2,2,1,1,1,1],[4,4,4,2,2,2,2,2,2,1,1],[4,4,4,2,2,2,2,2,2,2],[4,4,4,3,1,1,1,1,1,1,1,1,1,1,1],[4,4,4,3,2,1,1,1,1,1,1,1,1,1],[4,4,4,3,2,2,1,1,1,1,1,1,1],[4,4,4,3,2,2,2,1,1,1,1,1],[4,4,4,3,2,2,2,2,1,1,1]]
theorem src47 : rows47.all sourceCheck = true := by decide +kernel
theorem norm47 : (rows47.map (sourceTerm 26 X)).sum = (2139201191692651806720000 : ℤ) := by decide +kernel
theorem pos47 : (rows47.map (finiteEnergyTerm 26 X true)).sum = (140335313106278579455369082880000 : ℤ) := by decide +kernel
theorem neg47 : (rows47.map (finiteEnergyTerm 26 X false)).sum = (136956549692227196162842490880000 : ℤ) := by decide +kernel
theorem trg47 : rows47.all targetCheck = true := by
  unfold targetCheck
  rw [←ready47]
  decide +kernel

def rows48 : List (List ℕ) := [[4,4,4,3,2,2,2,2,2,1],[4,4,4,3,3,1,1,1,1,1,1,1,1],[4,4,4,3,3,2,1,1,1,1,1,1],[4,4,4,3,3,2,2,1,1,1,1],[4,4,4,3,3,2,2,2,1,1],[4,4,4,3,3,2,2,2,2],[4,4,4,3,3,3,1,1,1,1,1],[4,4,4,3,3,3,2,1,1,1],[4,4,4,3,3,3,2,2,1],[4,4,4,3,3,3,3,1,1],[4,4,4,3,3,3,3,2],[4,4,4,4,1,1,1,1,1,1,1,1,1,1],[4,4,4,4,2,1,1,1,1,1,1,1,1],[4,4,4,4,2,2,1,1,1,1,1,1],[4,4,4,4,2,2,2,1,1,1,1],[4,4,4,4,2,2,2,2,1,1]]
theorem src48 : rows48.all sourceCheck = true := by decide +kernel
theorem norm48 : (rows48.map (sourceTerm 26 X)).sum = (1390982122867227770880000 : ℤ) := by decide +kernel
theorem pos48 : (rows48.map (finiteEnergyTerm 26 X true)).sum = (3232844184459986354849310720000 : ℤ) := by decide +kernel
theorem neg48 : (rows48.map (finiteEnergyTerm 26 X false)).sum = (3488047021060902401046865920000 : ℤ) := by decide +kernel
theorem trg48 : rows48.all targetCheck = true := by decide +kernel

def rows49 : List (List ℕ) := [[4,4,4,4,2,2,2,2,2],[4,4,4,4,3,1,1,1,1,1,1,1],[4,4,4,4,3,2,1,1,1,1,1],[4,4,4,4,3,2,2,1,1,1],[4,4,4,4,3,2,2,2,1],[4,4,4,4,3,3,1,1,1,1],[4,4,4,4,3,3,2,1,1],[4,4,4,4,3,3,2,2],[4,4,4,4,3,3,3,1],[4,4,4,4,4,1,1,1,1,1,1],[4,4,4,4,4,2,1,1,1,1],[4,4,4,4,4,2,2,1,1],[4,4,4,4,4,2,2,2],[4,4,4,4,4,3,1,1,1],[4,4,4,4,4,3,2,1],[4,4,4,4,4,3,3]]
theorem src49 : rows49.all sourceCheck = true := by decide +kernel
theorem norm49 : (rows49.map (sourceTerm 26 X)).sum = (793513291568552755200000 : ℤ) := by decide +kernel
theorem pos49 : (rows49.map (finiteEnergyTerm 26 X true)).sum = (4349077577811708886861516800000 : ℤ) := by decide +kernel
theorem neg49 : (rows49.map (finiteEnergyTerm 26 X false)).sum = (4379954580304214630835916800000 : ℤ) := by decide +kernel
theorem trg49 : rows49.all targetCheck = true := by decide +kernel

def rows50 : List (List ℕ) := [[4,4,4,4,4,4,1,1],[4,4,4,4,4,4,2]]
theorem src50 : rows50.all sourceCheck = true := by decide +kernel
theorem norm50 : (rows50.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos50 : (rows50.map (finiteEnergyTerm 26 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg50 : (rows50.map (finiteEnergyTerm 26 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg50 : rows50.all targetCheck = true := by decide +kernel

def rows51 : List (List ℕ) := [[5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src51 : rows51.all sourceCheck = true := by decide +kernel
theorem norm51 : (rows51.map (sourceTerm 26 X)).sum = (648652896912940920000000 : ℤ) := by decide +kernel
theorem pos51 : (rows51.map (finiteEnergyTerm 26 X true)).sum = (266513746570866269511788681990980920000000 : ℤ) := by decide +kernel
theorem neg51 : (rows51.map (finiteEnergyTerm 26 X false)).sum = (266513744907737106802327899574900920000000 : ℤ) := by decide +kernel
theorem trg51 : rows51.all targetCheck = true := by decide +kernel


#print axioms trg51
end
end KiwiLean.S0047.FiniteAtlas26
