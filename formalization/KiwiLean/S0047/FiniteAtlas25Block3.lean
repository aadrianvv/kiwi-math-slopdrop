import KiwiLean.S0047.FiniteEndpointFacts
import KiwiLean.S0047.FiniteAtlas25Tree5
import KiwiLean.S0047.FiniteAtlas25Data
namespace KiwiLean.S0047.FiniteAtlas25
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


theorem fact3x4680x8106 : directEndpoint [4,3,3,3] [2,2,2,2,1,1,1,1,1] = (-8 : ℤ) := by
  decide +kernel

theorem fact3x5408x8106 : directEndpoint [6,3,2,2] [2,2,2,2,1,1,1,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact3x6432x8106 : directEndpoint [6,3,3,1] [2,2,2,2,1,1,1,1,1] = (-16 : ℤ) := by
  decide +kernel

theorem fact3x18720x32426 : directEndpoint [6,3,3,3] [2,2,2,2,2,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([4,3,3,3],-8),([6,3,2,2],36),([6,3,3,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x4680x8106,fact3x5408x8106,fact3x6432x8106,by simp⟩

theorem fact3x21632x32426 : directEndpoint [8,3,2,2] [2,2,2,2,2,1,1,1,1,1] = (96 : ℤ) := by
  decide +kernel

theorem fact3x6784x8106 : directEndpoint [8,2,2,1] [2,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem fact3x7296x8106 : directEndpoint [8,3,1,1] [2,2,2,2,1,1,1,1,1] = (-36 : ℤ) := by
  decide +kernel

theorem fact3x25728x32426 : directEndpoint [8,3,3,1] [2,2,2,2,2,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([6,3,3,1],-16),([8,2,2,1],8),([8,3,1,1],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x6432x8106,fact3x6784x8106,fact3x7296x8106,by simp⟩

theorem fact3x74880x129706 : directEndpoint [8,3,3,3] [2,2,2,2,2,2,1,1,1,1,1] = (-216 : ℤ) := by
  refine certified_endpoint [([6,3,3,3],-60),([8,3,2,2],96),([8,3,3,1],-60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x18720x32426,fact3x21632x32426,fact3x25728x32426,by simp⟩

theorem fact3x29184x32426 : directEndpoint [10,3,1,1] [2,2,2,2,2,1,1,1,1,1] = (-64 : ℤ) := by
  decide +kernel

theorem fact3x20992x32426 : directEndpoint [10,3,2] [2,2,2,2,2,1,1,1,1,1] = (40 : ℤ) := by
  decide +kernel

theorem fact3x86528x129706 : directEndpoint [10,3,2,2] [2,2,2,2,2,2,1,1,1,1,1] = (200 : ℤ) := by
  refine certified_endpoint [([8,3,2,2],96),([10,3,1,1],-64),([10,3,2],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x21632x32426,fact3x29184x32426,fact3x20992x32426,by simp⟩

theorem fact3x27136x32426 : directEndpoint [10,2,2,1] [2,2,2,2,2,1,1,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact3x102912x129706 : directEndpoint [10,3,3,1] [2,2,2,2,2,2,1,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([8,3,3,1],-60),([10,2,2,1],20),([10,3,1,1],-64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x25728x32426,fact3x27136x32426,fact3x29184x32426,by simp⟩

theorem fact3x299520x518826 : directEndpoint [10,3,3,3] [2,2,2,2,2,2,2,1,1,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([8,3,3,3],-216),([10,3,2,2],200),([10,3,3,1],-144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x74880x129706,fact3x86528x129706,fact3x102912x129706,by simp⟩

theorem fact3x30720x32426 : directEndpoint [12,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-16 : ℤ) := by
  decide +kernel

theorem fact3x18432x32426 : directEndpoint [12,3] [2,2,2,2,2,1,1,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact3x116736x129706 : directEndpoint [12,3,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-100 : ℤ) := by
  refine certified_endpoint [([10,3,1,1],-64),([12,1,1,1],-16),([12,3],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x29184x32426,fact3x30720x32426,fact3x18432x32426,by simp⟩

theorem fact3x83968x129706 : directEndpoint [12,3,2] [2,2,2,2,2,2,1,1,1,1,1] = (60 : ℤ) := by
  decide +kernel

theorem fact3x346112x518826 : directEndpoint [12,3,2,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (360 : ℤ) := by
  refine certified_endpoint [([10,3,2,2],200),([12,3,1,1],-100),([12,3,2],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x86528x129706,fact3x116736x129706,fact3x83968x129706,by simp⟩

theorem fact3x108544x129706 : directEndpoint [12,2,2,1] [2,2,2,2,2,2,1,1,1,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact3x411648x518826 : directEndpoint [12,3,3,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([10,3,3,1],-144),([12,2,2,1],36),([12,3,1,1],-100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x102912x129706,fact3x108544x129706,fact3x116736x129706,by simp⟩

theorem fact3x1198080x2075306 : directEndpoint [12,3,3,3] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-1200 : ℤ) := by
  refine certified_endpoint [([10,3,3,3],-560),([12,3,2,2],360),([12,3,3,1],-280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x299520x518826,fact3x346112x518826,fact3x411648x518826,by simp⟩

theorem fact3x122880x129706 : directEndpoint [14,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact3x73728x129706 : directEndpoint [14,3] [2,2,2,2,2,2,1,1,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem fact3x466944x518826 : directEndpoint [14,3,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([12,3,1,1],-100),([14,1,1,1],-20),([14,3],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x116736x129706,fact3x122880x129706,fact3x73728x129706,by simp⟩

theorem fact3x335872x518826 : directEndpoint [14,3,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (84 : ℤ) := by
  decide +kernel

theorem fact3x1384448x2075306 : directEndpoint [14,3,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (588 : ℤ) := by
  refine certified_endpoint [([12,3,2,2],360),([14,3,1,1],-144),([14,3,2],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x346112x518826,fact3x466944x518826,fact3x335872x518826,by simp⟩

theorem fact3x434176x518826 : directEndpoint [14,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([12,2,2,1],36),([14,1,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x108544x129706,fact3x122880x129706,by simp⟩

theorem fact3x1646592x2075306 : directEndpoint [14,3,3,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-480 : ℤ) := by
  refine certified_endpoint [([12,3,3,1],-280),([14,2,2,1],56),([14,3,1,1],-144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x411648x518826,fact3x434176x518826,fact3x466944x518826,by simp⟩

theorem fact3x4792320x8301226 : directEndpoint [14,3,3,3] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (-2268 : ℤ) := by
  refine certified_endpoint [([12,3,3,3],-1200),([14,3,2,2],588),([14,3,3,1],-480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1198080x2075306,fact3x1384448x2075306,fact3x1646592x2075306,by simp⟩

theorem fact3x491520x518826 : directEndpoint [16,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-24 : ℤ) := by
  decide +kernel

theorem fact3x294912x518826 : directEndpoint [16,3] [2,2,2,2,2,2,2,1,1,1,1,1] = (28 : ℤ) := by
  decide +kernel

theorem fact3x1867776x2075306 : directEndpoint [16,3,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-196 : ℤ) := by
  refine certified_endpoint [([14,3,1,1],-144),([16,1,1,1],-24),([16,3],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x466944x518826,fact3x491520x518826,fact3x294912x518826,by simp⟩

theorem fact3x1343488x2075306 : directEndpoint [16,3,2] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (112 : ℤ) := by
  decide +kernel

theorem fact3x5537792x8301226 : directEndpoint [16,3,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (896 : ℤ) := by
  refine certified_endpoint [([14,3,2,2],588),([16,3,1,1],-196),([16,3,2],112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1384448x2075306,fact3x1867776x2075306,fact3x1343488x2075306,by simp⟩

theorem fact3x1736704x2075306 : directEndpoint [16,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([14,2,2,1],56),([16,1,1,1],-24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x434176x518826,fact3x491520x518826,by simp⟩

theorem fact3x6586368x8301226 : directEndpoint [16,3,3,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (-756 : ℤ) := by
  refine certified_endpoint [([14,3,3,1],-480),([16,2,2,1],80),([16,3,1,1],-196)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1646592x2075306,fact3x1736704x2075306,fact3x1867776x2075306,by simp⟩

theorem fact3x19169280x33204906 : directEndpoint [16,3,3,3] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (-3920 : ℤ) := by
  refine certified_endpoint [([14,3,3,3],-2268),([16,3,2,2],896),([16,3,3,1],-756)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x4792320x8301226,fact3x5537792x8301226,fact3x6586368x8301226,by simp⟩

theorem fact3x4680x7850 : directEndpoint [4,3,3,3] [2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact3x5408x7850 : directEndpoint [6,3,2,2] [2,2,2,2,2,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem fact3x6432x7850 : directEndpoint [6,3,3,1] [2,2,2,2,2,1,1,1] = (-40 : ℤ) := by
  decide +kernel

theorem fact3x18720x31402 : directEndpoint [6,3,3,3] [2,2,2,2,2,2,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([4,3,3,3],-20),([6,3,2,2],30),([6,3,3,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x4680x7850,fact3x5408x7850,fact3x6432x7850,by simp⟩

theorem fact3x21632x31402 : directEndpoint [8,3,2,2] [2,2,2,2,2,2,1,1,1] = (72 : ℤ) := by
  decide +kernel

theorem fact3x6784x7850 : directEndpoint [8,2,2,1] [2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact3x7296x7850 : directEndpoint [8,3,1,1] [2,2,2,2,2,1,1,1] = (-30 : ℤ) := by
  decide +kernel

theorem fact3x25728x31402 : directEndpoint [8,3,3,1] [2,2,2,2,2,2,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([6,3,3,1],-40),([8,2,2,1],20),([8,3,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x6432x7850,fact3x6784x7850,fact3x7296x7850,by simp⟩

theorem fact3x74880x125610 : directEndpoint [8,3,3,3] [2,2,2,2,2,2,2,1,1,1] = (-252 : ℤ) := by
  refine certified_endpoint [([6,3,3,3],-90),([8,3,2,2],72),([8,3,3,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x18720x31402,fact3x21632x31402,fact3x25728x31402,by simp⟩

theorem fact3x29184x31402 : directEndpoint [10,3,1,1] [2,2,2,2,2,2,1,1,1] = (-48 : ℤ) := by
  decide +kernel

theorem fact3x20992x31402 : directEndpoint [10,3,2] [2,2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact3x86528x125610 : directEndpoint [10,3,2,2] [2,2,2,2,2,2,2,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([8,3,2,2],72),([10,3,1,1],-48),([10,3,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x21632x31402,fact3x29184x31402,fact3x20992x31402,by simp⟩

theorem fact3x27136x31402 : directEndpoint [10,2,2,1] [2,2,2,2,2,2,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem fact3x102912x125610 : directEndpoint [10,3,3,1] [2,2,2,2,2,2,2,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([8,3,3,1],-90),([10,2,2,1],30),([10,3,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x25728x31402,fact3x27136x31402,fact3x29184x31402,by simp⟩

theorem fact3x299520x502442 : directEndpoint [10,3,3,3] [2,2,2,2,2,2,2,2,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([8,3,3,3],-252),([10,3,2,2],140),([10,3,3,1],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x74880x125610,fact3x86528x125610,fact3x102912x125610,by simp⟩

theorem fact3x30720x31402 : directEndpoint [12,1,1,1] [2,2,2,2,2,2,1,1,1] = (-12 : ℤ) := by
  decide +kernel

theorem fact3x18432x31402 : directEndpoint [12,3] [2,2,2,2,2,2,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem fact3x116736x125610 : directEndpoint [12,3,1,1] [2,2,2,2,2,2,2,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([10,3,1,1],-48),([12,1,1,1],-12),([12,3],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x29184x31402,fact3x30720x31402,fact3x18432x31402,by simp⟩

theorem fact3x83968x125610 : directEndpoint [12,3,2] [2,2,2,2,2,2,2,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem fact3x346112x502442 : directEndpoint [12,3,2,2] [2,2,2,2,2,2,2,2,1,1,1] = (240 : ℤ) := by
  refine certified_endpoint [([10,3,2,2],140),([12,3,1,1],-70),([12,3,2],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x86528x125610,fact3x116736x125610,fact3x83968x125610,by simp⟩

theorem fact3x108544x125610 : directEndpoint [12,2,2,1] [2,2,2,2,2,2,2,1,1,1] = (42 : ℤ) := by
  decide +kernel

theorem fact3x411648x502442 : directEndpoint [12,3,3,1] [2,2,2,2,2,2,2,2,1,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([10,3,3,1],-168),([12,2,2,1],42),([12,3,1,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x102912x125610,fact3x108544x125610,fact3x116736x125610,by simp⟩

theorem fact3x1198080x2009770 : directEndpoint [12,3,3,3] [2,2,2,2,2,2,2,2,2,1,1,1] = (-1080 : ℤ) := by
  refine certified_endpoint [([10,3,3,3],-560),([12,3,2,2],240),([12,3,3,1],-280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x299520x502442,fact3x346112x502442,fact3x411648x502442,by simp⟩

theorem fact3x122880x125610 : directEndpoint [14,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (-14 : ℤ) := by
  decide +kernel

theorem fact3x73728x125610 : directEndpoint [14,3] [2,2,2,2,2,2,2,1,1,1] = (12 : ℤ) := by
  decide +kernel

theorem fact3x466944x502442 : directEndpoint [14,3,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-96 : ℤ) := by
  refine certified_endpoint [([12,3,1,1],-70),([14,1,1,1],-14),([14,3],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x116736x125610,fact3x122880x125610,fact3x73728x125610,by simp⟩

theorem fact3x335872x502442 : directEndpoint [14,3,2] [2,2,2,2,2,2,2,2,1,1,1] = (42 : ℤ) := by
  decide +kernel

theorem fact3x1384448x2009770 : directEndpoint [14,3,2,2] [2,2,2,2,2,2,2,2,2,1,1,1] = (378 : ℤ) := by
  refine certified_endpoint [([12,3,2,2],240),([14,3,1,1],-96),([14,3,2],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x346112x502442,fact3x466944x502442,fact3x335872x502442,by simp⟩

theorem fact3x434176x502442 : directEndpoint [14,2,2,1] [2,2,2,2,2,2,2,2,1,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([12,2,2,1],42),([14,1,1,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x108544x125610,fact3x122880x125610,by simp⟩

theorem fact3x1646592x2009770 : directEndpoint [14,3,3,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (-432 : ℤ) := by
  refine certified_endpoint [([12,3,3,1],-280),([14,2,2,1],56),([14,3,1,1],-96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x411648x502442,fact3x434176x502442,fact3x466944x502442,by simp⟩

theorem fact3x4792320x8039082 : directEndpoint [14,3,3,3] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (-1890 : ℤ) := by
  refine certified_endpoint [([12,3,3,3],-1080),([14,3,2,2],378),([14,3,3,1],-432)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1198080x2009770,fact3x1384448x2009770,fact3x1646592x2009770,by simp⟩

theorem fact3x491520x502442 : directEndpoint [16,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-16 : ℤ) := by
  decide +kernel

theorem fact3x294912x502442 : directEndpoint [16,3] [2,2,2,2,2,2,2,2,1,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact3x1867776x2009770 : directEndpoint [16,3,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (-126 : ℤ) := by
  refine certified_endpoint [([14,3,1,1],-96),([16,1,1,1],-16),([16,3],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x466944x502442,fact3x491520x502442,fact3x294912x502442,by simp⟩

theorem fact3x1343488x2009770 : directEndpoint [16,3,2] [2,2,2,2,2,2,2,2,2,1,1,1] = (56 : ℤ) := by
  decide +kernel

theorem fact3x5537792x8039082 : directEndpoint [16,3,2,2] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (560 : ℤ) := by
  refine certified_endpoint [([14,3,2,2],378),([16,3,1,1],-126),([16,3,2],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1384448x2009770,fact3x1867776x2009770,fact3x1343488x2009770,by simp⟩

theorem fact3x1736704x2009770 : directEndpoint [16,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (72 : ℤ) := by
  refine certified_endpoint [([14,2,2,1],56),([16,1,1,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x434176x502442,fact3x491520x502442,by simp⟩

theorem fact3x6586368x8039082 : directEndpoint [16,3,3,1] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (-630 : ℤ) := by
  refine certified_endpoint [([14,3,3,1],-432),([16,2,2,1],72),([16,3,1,1],-126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1646592x2009770,fact3x1736704x2009770,fact3x1867776x2009770,by simp⟩

theorem fact3x19169280x32156330 : directEndpoint [16,3,3,3] [2,2,2,2,2,2,2,2,2,2,2,1,1,1] = (-3080 : ℤ) := by
  refine certified_endpoint [([14,3,3,3],-1890),([16,3,2,2],560),([16,3,3,1],-630)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x4792320x8039082,fact3x5537792x8039082,fact3x6586368x8039082,by simp⟩

theorem fact3x4680x8170 : directEndpoint [4,3,3,3] [2,2,2,1,1,1,1,1,1,1] = (4 : ℤ) := by
  decide +kernel

theorem fact3x5408x8170 : directEndpoint [6,3,2,2] [2,2,2,1,1,1,1,1,1,1] = (42 : ℤ) := by
  decide +kernel

theorem fact3x6432x8170 : directEndpoint [6,3,3,1] [2,2,2,1,1,1,1,1,1,1] = (32 : ℤ) := by
  decide +kernel

theorem fact3x18720x32682 : directEndpoint [6,3,3,3] [2,2,2,2,1,1,1,1,1,1,1] = (-6 : ℤ) := by
  refine certified_endpoint [([4,3,3,3],4),([6,3,2,2],42),([6,3,3,1],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x4680x8170,fact3x5408x8170,fact3x6432x8170,by simp⟩

theorem fact3x21632x32682 : directEndpoint [8,3,2,2] [2,2,2,2,1,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem fact3x6784x8170 : directEndpoint [8,2,2,1] [2,2,2,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  decide +kernel

theorem fact3x7296x8170 : directEndpoint [8,3,1,1] [2,2,2,1,1,1,1,1,1,1] = (-18 : ℤ) := by
  decide +kernel

theorem fact3x25728x32682 : directEndpoint [8,3,3,1] [2,2,2,2,1,1,1,1,1,1,1] = (42 : ℤ) := by
  refine certified_endpoint [([6,3,3,1],32),([8,2,2,1],-28),([8,3,1,1],-18)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x6432x8170,fact3x6784x8170,fact3x7296x8170,by simp⟩

theorem fact3x74880x130730 : directEndpoint [8,3,3,3] [2,2,2,2,2,1,1,1,1,1,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([6,3,3,3],-6),([8,3,2,2],120),([8,3,3,1],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x18720x32682,fact3x21632x32682,fact3x25728x32682,by simp⟩

theorem fact3x29184x32682 : directEndpoint [10,3,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-48 : ℤ) := by
  decide +kernel

theorem fact3x20992x32682 : directEndpoint [10,3,2] [2,2,2,2,1,1,1,1,1,1,1] = (92 : ℤ) := by
  decide +kernel

theorem fact3x86528x130730 : directEndpoint [10,3,2,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (260 : ℤ) := by
  refine certified_endpoint [([8,3,2,2],120),([10,3,1,1],-48),([10,3,2],92)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x21632x32682,fact3x29184x32682,fact3x20992x32682,by simp⟩

theorem fact3x27136x32682 : directEndpoint [10,2,2,1] [2,2,2,2,1,1,1,1,1,1,1] = (-30 : ℤ) := by
  decide +kernel

theorem fact3x102912x130730 : directEndpoint [10,3,3,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (24 : ℤ) := by
  refine certified_endpoint [([8,3,3,1],42),([10,2,2,1],-30),([10,3,1,1],-48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x25728x32682,fact3x27136x32682,fact3x29184x32682,by simp⟩

theorem fact3x299520x522922 : directEndpoint [10,3,3,3] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-320 : ℤ) := by
  refine certified_endpoint [([8,3,3,3],-84),([10,3,2,2],260),([10,3,3,1],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x74880x130730,fact3x86528x130730,fact3x102912x130730,by simp⟩

theorem fact3x30720x32682 : directEndpoint [12,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-4 : ℤ) := by
  decide +kernel

theorem fact3x18432x32682 : directEndpoint [12,3] [2,2,2,2,1,1,1,1,1,1,1] = (38 : ℤ) := by
  decide +kernel

theorem fact3x116736x130730 : directEndpoint [12,3,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-90 : ℤ) := by
  refine certified_endpoint [([10,3,1,1],-48),([12,1,1,1],-4),([12,3],38)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x29184x32682,fact3x30720x32682,fact3x18432x32682,by simp⟩

theorem fact3x83968x130730 : directEndpoint [12,3,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (130 : ℤ) := by
  decide +kernel

theorem fact3x346112x522922 : directEndpoint [12,3,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (480 : ℤ) := by
  refine certified_endpoint [([10,3,2,2],260),([12,3,1,1],-90),([12,3,2],130)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x86528x130730,fact3x116736x130730,fact3x83968x130730,by simp⟩

theorem fact3x108544x130730 : directEndpoint [12,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-26 : ℤ) := by
  decide +kernel

theorem fact3x411648x522922 : directEndpoint [12,3,3,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([10,3,3,1],24),([12,2,2,1],-26),([12,3,1,1],-90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x102912x130730,fact3x108544x130730,fact3x116736x130730,by simp⟩

theorem fact3x1198080x2091690 : directEndpoint [12,3,3,3] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-840 : ℤ) := by
  refine certified_endpoint [([10,3,3,3],-320),([12,3,2,2],480),([12,3,3,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x299520x522922,fact3x346112x522922,fact3x411648x522922,by simp⟩

theorem fact3x122880x130730 : directEndpoint [14,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem fact3x73728x130730 : directEndpoint [14,3] [2,2,2,2,2,1,1,1,1,1,1,1] = (44 : ℤ) := by
  decide +kernel

theorem fact3x466944x522922 : directEndpoint [14,3,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([12,3,1,1],-90),([14,1,1,1],-10),([14,3],44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x116736x130730,fact3x122880x130730,fact3x73728x130730,by simp⟩

theorem fact3x335872x522922 : directEndpoint [14,3,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (174 : ℤ) := by
  decide +kernel

theorem fact3x1384448x2091690 : directEndpoint [14,3,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (798 : ℤ) := by
  refine certified_endpoint [([12,3,2,2],480),([14,3,1,1],-144),([14,3,2],174)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x346112x522922,fact3x466944x522922,fact3x335872x522922,by simp⟩

theorem fact3x434176x522922 : directEndpoint [14,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-16 : ℤ) := by
  refine certified_endpoint [([12,2,2,1],-26),([14,1,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x108544x130730,fact3x122880x130730,by simp⟩

theorem fact3x1646592x2091690 : directEndpoint [14,3,3,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([12,3,3,1],-40),([14,2,2,1],-16),([14,3,1,1],-144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x411648x522922,fact3x434176x522922,fact3x466944x522922,by simp⟩

theorem fact3x4792320x8366762 : directEndpoint [14,3,3,3] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-1806 : ℤ) := by
  refine certified_endpoint [([12,3,3,3],-840),([14,3,2,2],798),([14,3,3,1],-168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1198080x2091690,fact3x1384448x2091690,fact3x1646592x2091690,by simp⟩

theorem fact3x491520x522922 : directEndpoint [16,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-16 : ℤ) := by
  decide +kernel

theorem fact3x294912x522922 : directEndpoint [16,3] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (50 : ℤ) := by
  decide +kernel

theorem fact3x1867776x2091690 : directEndpoint [16,3,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([14,3,1,1],-144),([16,1,1,1],-16),([16,3],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x466944x522922,fact3x491520x522922,fact3x294912x522922,by simp⟩

theorem fact3x1343488x2091690 : directEndpoint [16,3,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (224 : ℤ) := by
  decide +kernel

theorem fact3x5537792x8366762 : directEndpoint [16,3,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (1232 : ℤ) := by
  refine certified_endpoint [([14,3,2,2],798),([16,3,1,1],-210),([16,3,2],224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1384448x2091690,fact3x1867776x2091690,fact3x1343488x2091690,by simp⟩

theorem fact3x1736704x2091690 : directEndpoint [16,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([14,2,2,1],-16),([16,1,1,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x434176x522922,fact3x491520x522922,by simp⟩

theorem fact3x6586368x8366762 : directEndpoint [16,3,3,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-378 : ℤ) := by
  refine certified_endpoint [([14,3,3,1],-168),([16,2,2,1],0),([16,3,1,1],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1646592x2091690,fact3x1736704x2091690,fact3x1867776x2091690,by simp⟩

theorem fact3x19169280x33467050 : directEndpoint [16,3,3,3] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-3416 : ℤ) := by
  refine certified_endpoint [([14,3,3,3],-1806),([16,3,2,2],1232),([16,3,3,1],-378)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x4792320x8366762,fact3x5537792x8366762,fact3x6586368x8366762,by simp⟩

private theorem ready20 : reuseEndpoint [(([16,3,3,3],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1]),-3920),(([16,3,3,3],[2,2,2,2,2,2,2,2,2,2,2,1,1,1]),-3080),(([16,3,3,3],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1]),-3416)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x19169280x33204906,fact3x19169280x32156330,fact3x19169280x33467050,by simp⟩

theorem fact3x6800x8106 : directEndpoint [5,3,2,2,1] [2,2,2,2,1,1,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem fact3x7744x8106 : directEndpoint [7,3,1,1,1] [2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  decide +kernel

theorem fact3x27200x32426 : directEndpoint [7,3,2,2,1] [2,2,2,2,2,1,1,1,1,1] = (50 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,1],10),([7,3,1,1,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x6800x8106,fact3x7744x8106,by simp⟩

theorem fact3x7936x8106 : directEndpoint [9,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (-17 : ℤ) := by
  decide +kernel

theorem fact3x6400x8106 : directEndpoint [9,3,1] [2,2,2,2,1,1,1,1,1] = (13 : ℤ) := by
  decide +kernel

theorem fact3x30976x32426 : directEndpoint [9,3,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([7,3,1,1,1],-40),([9,1,1,1,1],-17),([9,3,1],13)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x7744x8106,fact3x7936x8106,fact3x6400x8106,by simp⟩

theorem fact3x108800x129706 : directEndpoint [9,3,2,2,1] [2,2,2,2,2,2,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([7,3,2,2,1],50),([9,3,1,1,1],-70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x27200x32426,fact3x30976x32426,by simp⟩

theorem fact3x31744x32426 : directEndpoint [11,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-19 : ℤ) := by
  decide +kernel

theorem fact3x25600x32426 : directEndpoint [11,3,1] [2,2,2,2,2,1,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem fact3x123904x129706 : directEndpoint [11,3,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-104 : ℤ) := by
  refine certified_endpoint [([9,3,1,1,1],-70),([11,1,1,1,1],-19),([11,3,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x30976x32426,fact3x31744x32426,fact3x25600x32426,by simp⟩

theorem fact3x435200x518826 : directEndpoint [11,3,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (224 : ℤ) := by
  refine certified_endpoint [([9,3,2,2,1],120),([11,3,1,1,1],-104)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x108800x129706,fact3x123904x129706,by simp⟩

theorem fact3x126976x129706 : directEndpoint [13,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact3x102400x129706 : directEndpoint [13,3,1] [2,2,2,2,2,2,1,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem fact3x495616x518826 : directEndpoint [13,3,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([11,3,1,1,1],-104),([13,1,1,1,1],-20),([13,3,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x123904x129706,fact3x126976x129706,fact3x102400x129706,by simp⟩

theorem fact3x1740800x2075306 : directEndpoint [13,3,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (364 : ℤ) := by
  refine certified_endpoint [([11,3,2,2,1],224),([13,3,1,1,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x435200x518826,fact3x495616x518826,by simp⟩

theorem fact3x507904x518826 : directEndpoint [15,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact3x409600x518826 : directEndpoint [15,3,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem fact3x1982464x2075306 : directEndpoint [15,3,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-176 : ℤ) := by
  refine certified_endpoint [([13,3,1,1,1],-140),([15,1,1,1,1],-20),([15,3,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x495616x518826,fact3x507904x518826,fact3x409600x518826,by simp⟩

theorem fact3x6963200x8301226 : directEndpoint [15,3,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (540 : ℤ) := by
  refine certified_endpoint [([13,3,2,2,1],364),([15,3,1,1,1],-176)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1740800x2075306,fact3x1982464x2075306,by simp⟩

theorem fact3x458752x518826 : directEndpoint [17,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-1 : ℤ) := by
  decide +kernel

theorem fact3x2031616x2075306 : directEndpoint [17,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-19 : ℤ) := by
  refine certified_endpoint [([15,1,1,1,1],-20),([17,1,1],-1)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x507904x518826,fact3x458752x518826,by simp⟩

theorem fact3x1638400x2075306 : directEndpoint [17,3,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem fact3x7929856x8301226 : directEndpoint [17,3,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([15,3,1,1,1],-176),([17,1,1,1,1],-19),([17,3,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1982464x2075306,fact3x2031616x2075306,fact3x1638400x2075306,by simp⟩

theorem fact3x27852800x33204906 : directEndpoint [17,3,2,2,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (750 : ℤ) := by
  refine certified_endpoint [([15,3,2,2,1],540),([17,3,1,1,1],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x6963200x8301226,fact3x7929856x8301226,by simp⟩

theorem fact3x6800x7850 : directEndpoint [5,3,2,2,1] [2,2,2,2,2,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem fact3x7744x7850 : directEndpoint [7,3,1,1,1] [2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact3x27200x31402 : directEndpoint [7,3,2,2,1] [2,2,2,2,2,2,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([5,3,2,2,1],10),([7,3,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x6800x7850,fact3x7744x7850,by simp⟩

theorem fact3x7936x7850 : directEndpoint [9,1,1,1,1] [2,2,2,2,2,1,1,1] = (5 : ℤ) := by
  decide +kernel

theorem fact3x6400x7850 : directEndpoint [9,3,1] [2,2,2,2,2,1,1,1] = (-5 : ℤ) := by
  decide +kernel

theorem fact3x30976x31402 : directEndpoint [9,3,1,1,1] [2,2,2,2,2,2,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([7,3,1,1,1],0),([9,1,1,1,1],5),([9,3,1],-5)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x7744x7850,fact3x7936x7850,fact3x6400x7850,by simp⟩

theorem fact3x108800x125610 : directEndpoint [9,3,2,2,1] [2,2,2,2,2,2,2,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([7,3,2,2,1],10),([9,3,1,1,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x27200x31402,fact3x30976x31402,by simp⟩

theorem fact3x31744x31402 : directEndpoint [11,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (9 : ℤ) := by
  decide +kernel

theorem fact3x25600x31402 : directEndpoint [11,3,1] [2,2,2,2,2,2,1,1,1] = (-9 : ℤ) := by
  decide +kernel

theorem fact3x123904x125610 : directEndpoint [11,3,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (28 : ℤ) := by
  refine certified_endpoint [([9,3,1,1,1],10),([11,1,1,1,1],9),([11,3,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x30976x31402,fact3x31744x31402,fact3x25600x31402,by simp⟩

theorem fact3x435200x502442 : directEndpoint [11,3,2,2,1] [2,2,2,2,2,2,2,2,1,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([9,3,2,2,1],0),([11,3,1,1,1],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x108800x125610,fact3x123904x125610,by simp⟩

theorem fact3x126976x125610 : directEndpoint [13,1,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact3x102400x125610 : directEndpoint [13,3,1] [2,2,2,2,2,2,2,1,1,1] = (-14 : ℤ) := by
  decide +kernel

theorem fact3x495616x502442 : directEndpoint [13,3,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([11,3,1,1,1],28),([13,1,1,1,1],14),([13,3,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x123904x125610,fact3x126976x125610,fact3x102400x125610,by simp⟩

theorem fact3x1740800x2009770 : directEndpoint [13,3,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([11,3,2,2,1],-28),([13,3,1,1,1],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x435200x502442,fact3x495616x502442,by simp⟩

theorem fact3x507904x502442 : directEndpoint [15,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact3x409600x502442 : directEndpoint [15,3,1] [2,2,2,2,2,2,2,2,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact3x1982464x2009770 : directEndpoint [15,3,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (96 : ℤ) := by
  refine certified_endpoint [([13,3,1,1,1],56),([15,1,1,1,1],20),([15,3,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x495616x502442,fact3x507904x502442,fact3x409600x502442,by simp⟩

theorem fact3x6963200x8039082 : directEndpoint [15,3,2,2,1] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (-180 : ℤ) := by
  refine certified_endpoint [([13,3,2,2,1],-84),([15,3,1,1,1],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1740800x2009770,fact3x1982464x2009770,by simp⟩

theorem fact3x458752x502442 : directEndpoint [17,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-7 : ℤ) := by
  decide +kernel

theorem fact3x2031616x2009770 : directEndpoint [17,1,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (27 : ℤ) := by
  refine certified_endpoint [([15,1,1,1,1],20),([17,1,1],-7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x507904x502442,fact3x458752x502442,by simp⟩

theorem fact3x1638400x2009770 : directEndpoint [17,3,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (-27 : ℤ) := by
  decide +kernel

theorem fact3x7929856x8039082 : directEndpoint [17,3,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (150 : ℤ) := by
  refine certified_endpoint [([15,3,1,1,1],96),([17,1,1,1,1],27),([17,3,1],-27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1982464x2009770,fact3x2031616x2009770,fact3x1638400x2009770,by simp⟩

theorem fact3x27852800x32156330 : directEndpoint [17,3,2,2,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1] = (-330 : ℤ) := by
  refine certified_endpoint [([15,3,2,2,1],-180),([17,3,1,1,1],150)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x6963200x8039082,fact3x7929856x8039082,by simp⟩

private theorem ready26 : reuseEndpoint [(([17,3,2,2,1],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1]),750),(([17,3,2,2,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1]),-330)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x27852800x33204906,fact3x27852800x32156330,by simp⟩

theorem fact3x5456x8106 : directEndpoint [5,2,2,2,2] [2,2,2,2,1,1,1,1,1] = (-3 : ℤ) := by
  decide +kernel

theorem fact3x7488x8106 : directEndpoint [7,2,2,1,1] [2,2,2,2,1,1,1,1,1] = (27 : ℤ) := by
  decide +kernel

theorem fact3x5440x8106 : directEndpoint [7,2,2,2] [2,2,2,2,1,1,1,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact3x21824x32426 : directEndpoint [7,2,2,2,2] [2,2,2,2,2,1,1,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],-3),([7,2,2,1,1],27),([7,2,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x5456x8106,fact3x7488x8106,fact3x5440x8106,by simp⟩

theorem fact3x5376x8106 : directEndpoint [9,2,2] [2,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem fact3x29952x32426 : directEndpoint [9,2,2,1,1] [2,2,2,2,2,1,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([7,2,2,1,1],27),([9,1,1,1,1],-17),([9,2,2],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x7488x8106,fact3x7936x8106,fact3x5376x8106,by simp⟩

theorem fact3x21760x32426 : directEndpoint [9,2,2,2] [2,2,2,2,2,1,1,1,1,1] = (70 : ℤ) := by
  decide +kernel

theorem fact3x87296x129706 : directEndpoint [9,2,2,2,2] [2,2,2,2,2,2,1,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([7,2,2,2,2],6),([9,2,2,1,1],36),([9,2,2,2],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x21824x32426,fact3x29952x32426,fact3x21760x32426,by simp⟩

theorem fact3x21504x32426 : directEndpoint [11,2,2] [2,2,2,2,2,1,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem fact3x119808x129706 : directEndpoint [11,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([9,2,2,1,1],36),([11,1,1,1,1],-19),([11,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x29952x32426,fact3x31744x32426,fact3x21504x32426,by simp⟩

theorem fact3x29696x32426 : directEndpoint [11,2,1,1] [2,2,2,2,2,1,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem fact3x87040x129706 : directEndpoint [11,2,2,2] [2,2,2,2,2,2,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([9,2,2,2],70),([11,2,1,1],-35),([11,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x21760x32426,fact3x29696x32426,fact3x21504x32426,by simp⟩

theorem fact3x349184x518826 : directEndpoint [11,2,2,2,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([9,2,2,2,2],40),([11,2,2,1,1],40),([11,2,2,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x87296x129706,fact3x119808x129706,fact3x87040x129706,by simp⟩

theorem fact3x86016x129706 : directEndpoint [13,2,2] [2,2,2,2,2,2,1,1,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem fact3x479232x518826 : directEndpoint [13,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([11,2,2,1,1],40),([13,1,1,1,1],-20),([13,2,2],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x119808x129706,fact3x126976x129706,fact3x86016x129706,by simp⟩

theorem fact3x118784x129706 : directEndpoint [13,2,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem fact3x348160x518826 : directEndpoint [13,2,2,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (189 : ℤ) := by
  refine certified_endpoint [([11,2,2,2],120),([13,2,1,1],-45),([13,2,2],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x87040x129706,fact3x118784x129706,fact3x86016x129706,by simp⟩

theorem fact3x1396736x2075306 : directEndpoint [13,2,2,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (273 : ℤ) := by
  refine certified_endpoint [([11,2,2,2,2],120),([13,2,2,1,1],36),([13,2,2,2],189)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x349184x518826,fact3x479232x518826,fact3x348160x518826,by simp⟩

theorem fact3x344064x518826 : directEndpoint [15,2,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (35 : ℤ) := by
  decide +kernel

theorem fact3x1916928x2075306 : directEndpoint [15,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (21 : ℤ) := by
  refine certified_endpoint [([13,2,2,1,1],36),([15,1,1,1,1],-20),([15,2,2],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x479232x518826,fact3x507904x518826,fact3x344064x518826,by simp⟩

theorem fact3x475136x518826 : directEndpoint [15,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-56 : ℤ) := by
  decide +kernel

theorem fact3x1392640x2075306 : directEndpoint [15,2,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([13,2,2,2],189),([15,2,1,1],-56),([15,2,2],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x348160x518826,fact3x475136x518826,fact3x344064x518826,by simp⟩

theorem fact3x5586944x8301226 : directEndpoint [15,2,2,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (532 : ℤ) := by
  refine certified_endpoint [([13,2,2,2,2],273),([15,2,2,1,1],21),([15,2,2,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1396736x2075306,fact3x1916928x2075306,fact3x1392640x2075306,by simp⟩

theorem fact3x327680x518826 : directEndpoint [17,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (12 : ℤ) := by
  decide +kernel

theorem fact3x1376256x2075306 : directEndpoint [17,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (48 : ℤ) := by
  refine certified_endpoint [([15,2,2],35),([17,1,1],-1),([17,2],12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x344064x518826,fact3x458752x518826,fact3x327680x518826,by simp⟩

theorem fact3x7667712x8301226 : directEndpoint [17,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([15,2,2,1,1],21),([17,1,1,1,1],-19),([17,2,2],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1916928x2075306,fact3x2031616x2075306,fact3x1376256x2075306,by simp⟩

theorem fact3x1900544x2075306 : directEndpoint [17,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-68 : ℤ) := by
  decide +kernel

theorem fact3x5570560x8301226 : directEndpoint [17,2,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (396 : ℤ) := by
  refine certified_endpoint [([15,2,2,2],280),([17,2,1,1],-68),([17,2,2],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1392640x2075306,fact3x1900544x2075306,fact3x1376256x2075306,by simp⟩

theorem fact3x22347776x33204906 : directEndpoint [17,2,2,2,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (936 : ℤ) := by
  refine certified_endpoint [([15,2,2,2,2],532),([17,2,2,1,1],-8),([17,2,2,2],396)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x5586944x8301226,fact3x7667712x8301226,fact3x5570560x8301226,by simp⟩

theorem fact3x5456x7850 : directEndpoint [5,2,2,2,2] [2,2,2,2,2,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem fact3x7488x7850 : directEndpoint [7,2,2,1,1] [2,2,2,2,2,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem fact3x5440x7850 : directEndpoint [7,2,2,2] [2,2,2,2,2,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem fact3x21824x31402 : directEndpoint [7,2,2,2,2] [2,2,2,2,2,2,1,1,1] = (54 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],15),([7,2,2,1,1],-15),([7,2,2,2],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x5456x7850,fact3x7488x7850,fact3x5440x7850,by simp⟩

theorem fact3x5376x7850 : directEndpoint [9,2,2] [2,2,2,2,2,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem fact3x29952x31402 : directEndpoint [9,2,2,1,1] [2,2,2,2,2,2,1,1,1] = (-36 : ℤ) := by
  refine certified_endpoint [([7,2,2,1,1],-15),([9,1,1,1,1],5),([9,2,2],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x7488x7850,fact3x7936x7850,fact3x5376x7850,by simp⟩

theorem fact3x21760x31402 : directEndpoint [9,2,2,2] [2,2,2,2,2,2,1,1,1] = (50 : ℤ) := by
  decide +kernel

theorem fact3x87296x125610 : directEndpoint [9,2,2,2,2] [2,2,2,2,2,2,2,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([7,2,2,2,2],54),([9,2,2,1,1],-36),([9,2,2,2],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x21824x31402,fact3x29952x31402,fact3x21760x31402,by simp⟩

theorem fact3x21504x31402 : directEndpoint [11,2,2] [2,2,2,2,2,2,1,1,1] = (25 : ℤ) := by
  decide +kernel

theorem fact3x119808x125610 : directEndpoint [11,2,2,1,1] [2,2,2,2,2,2,2,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([9,2,2,1,1],-36),([11,1,1,1,1],9),([11,2,2],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x29952x31402,fact3x31744x31402,fact3x21504x31402,by simp⟩

theorem fact3x29696x31402 : directEndpoint [11,2,1,1] [2,2,2,2,2,2,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem fact3x87040x125610 : directEndpoint [11,2,2,2] [2,2,2,2,2,2,2,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([9,2,2,2],50),([11,2,1,1],-15),([11,2,2],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x21760x31402,fact3x29696x31402,fact3x21504x31402,by simp⟩

theorem fact3x349184x502442 : directEndpoint [11,2,2,2,2] [2,2,2,2,2,2,2,2,1,1,1] = (300 : ℤ) := by
  refine certified_endpoint [([9,2,2,2,2],140),([11,2,2,1,1],-70),([11,2,2,2],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x87296x125610,fact3x119808x125610,fact3x87040x125610,by simp⟩

theorem fact3x86016x125610 : directEndpoint [13,2,2] [2,2,2,2,2,2,2,1,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact3x479232x502442 : directEndpoint [13,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([11,2,2,1,1],-70),([13,1,1,1,1],14),([13,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x119808x125610,fact3x126976x125610,fact3x86016x125610,by simp⟩

theorem fact3x118784x125610 : directEndpoint [13,2,1,1] [2,2,2,2,2,2,2,1,1,1] = (-21 : ℤ) := by
  decide +kernel

theorem fact3x348160x502442 : directEndpoint [13,2,2,2] [2,2,2,2,2,2,2,2,1,1,1] = (147 : ℤ) := by
  refine certified_endpoint [([11,2,2,2],90),([13,2,1,1],-21),([13,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x87040x125610,fact3x118784x125610,fact3x86016x125610,by simp⟩

theorem fact3x1396736x2009770 : directEndpoint [13,2,2,2,2] [2,2,2,2,2,2,2,2,2,1,1,1] = (567 : ℤ) := by
  refine certified_endpoint [([11,2,2,2,2],300),([13,2,2,1,1],-120),([13,2,2,2],147)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x349184x502442,fact3x479232x502442,fact3x348160x502442,by simp⟩

theorem fact3x344064x502442 : directEndpoint [15,2,2] [2,2,2,2,2,2,2,2,1,1,1] = (49 : ℤ) := by
  decide +kernel

theorem fact3x1916928x2009770 : directEndpoint [15,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (-189 : ℤ) := by
  refine certified_endpoint [([13,2,2,1,1],-120),([15,1,1,1,1],20),([15,2,2],49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x479232x502442,fact3x507904x502442,fact3x344064x502442,by simp⟩

theorem fact3x475136x502442 : directEndpoint [15,2,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-28 : ℤ) := by
  decide +kernel

theorem fact3x1392640x2009770 : directEndpoint [15,2,2,2] [2,2,2,2,2,2,2,2,2,1,1,1] = (224 : ℤ) := by
  refine certified_endpoint [([13,2,2,2],147),([15,2,1,1],-28),([15,2,2],49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x348160x502442,fact3x475136x502442,fact3x344064x502442,by simp⟩

theorem fact3x5586944x8039082 : directEndpoint [15,2,2,2,2] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (980 : ℤ) := by
  refine certified_endpoint [([13,2,2,2,2],567),([15,2,2,1,1],-189),([15,2,2,2],224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1396736x2009770,fact3x1916928x2009770,fact3x1392640x2009770,by simp⟩

theorem fact3x327680x502442 : directEndpoint [17,2] [2,2,2,2,2,2,2,2,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem fact3x1376256x2009770 : directEndpoint [17,2,2] [2,2,2,2,2,2,2,2,2,1,1,1] = (64 : ℤ) := by
  refine certified_endpoint [([15,2,2],49),([17,1,1],-7),([17,2],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x344064x502442,fact3x458752x502442,fact3x327680x502442,by simp⟩

theorem fact3x7667712x8039082 : directEndpoint [17,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([15,2,2,1,1],-189),([17,1,1,1,1],27),([17,2,2],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1916928x2009770,fact3x2031616x2009770,fact3x1376256x2009770,by simp⟩

theorem fact3x1900544x2009770 : directEndpoint [17,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (-36 : ℤ) := by
  decide +kernel

theorem fact3x5570560x8039082 : directEndpoint [17,2,2,2] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (324 : ℤ) := by
  refine certified_endpoint [([15,2,2,2],224),([17,2,1,1],-36),([17,2,2],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1392640x2009770,fact3x1900544x2009770,fact3x1376256x2009770,by simp⟩

theorem fact3x22347776x32156330 : directEndpoint [17,2,2,2,2] [2,2,2,2,2,2,2,2,2,2,2,1,1,1] = (1584 : ℤ) := by
  refine certified_endpoint [([15,2,2,2,2],980),([17,2,2,1,1],-280),([17,2,2,2],324)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x5586944x8039082,fact3x7667712x8039082,fact3x5570560x8039082,by simp⟩

theorem fact3x5456x8170 : directEndpoint [5,2,2,2,2] [2,2,2,1,1,1,1,1,1,1] = (63 : ℤ) := by
  decide +kernel

theorem fact3x7488x8170 : directEndpoint [7,2,2,1,1] [2,2,2,1,1,1,1,1,1,1] = (-63 : ℤ) := by
  decide +kernel

theorem fact3x5440x8170 : directEndpoint [7,2,2,2] [2,2,2,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact3x21824x32682 : directEndpoint [7,2,2,2,2] [2,2,2,2,1,1,1,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],63),([7,2,2,1,1],-63),([7,2,2,2],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x5456x8170,fact3x7488x8170,fact3x5440x8170,by simp⟩

theorem fact3x7936x8170 : directEndpoint [9,1,1,1,1] [2,2,2,1,1,1,1,1,1,1] = (-27 : ℤ) := by
  decide +kernel

theorem fact3x5376x8170 : directEndpoint [9,2,2] [2,2,2,1,1,1,1,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem fact3x29952x32682 : directEndpoint [9,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([7,2,2,1,1],-63),([9,1,1,1,1],-27),([9,2,2],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x7488x8170,fact3x7936x8170,fact3x5376x8170,by simp⟩

theorem fact3x21760x32682 : directEndpoint [9,2,2,2] [2,2,2,2,1,1,1,1,1,1,1] = (34 : ℤ) := by
  decide +kernel

theorem fact3x87296x130730 : directEndpoint [9,2,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (220 : ℤ) := by
  refine certified_endpoint [([7,2,2,2,2],126),([9,2,2,1,1],-60),([9,2,2,2],34)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x21824x32682,fact3x29952x32682,fact3x21760x32682,by simp⟩

theorem fact3x31744x32682 : directEndpoint [11,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-39 : ℤ) := by
  decide +kernel

theorem fact3x21504x32682 : directEndpoint [11,2,2] [2,2,2,2,1,1,1,1,1,1,1] = (29 : ℤ) := by
  decide +kernel

theorem fact3x119808x130730 : directEndpoint [11,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-50 : ℤ) := by
  refine certified_endpoint [([9,2,2,1,1],-60),([11,1,1,1,1],-39),([11,2,2],29)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x29952x32682,fact3x31744x32682,fact3x21504x32682,by simp⟩

theorem fact3x29696x32682 : directEndpoint [11,2,1,1] [2,2,2,2,1,1,1,1,1,1,1] = (-27 : ℤ) := by
  decide +kernel

theorem fact3x87040x130730 : directEndpoint [11,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([9,2,2,2],34),([11,2,1,1],-27),([11,2,2],29)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x21760x32682,fact3x29696x32682,fact3x21504x32682,by simp⟩

theorem fact3x349184x522922 : directEndpoint [11,2,2,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (360 : ℤ) := by
  refine certified_endpoint [([9,2,2,2,2],220),([11,2,2,1,1],-50),([11,2,2,2],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x87296x130730,fact3x119808x130730,fact3x87040x130730,by simp⟩

theorem fact3x126976x130730 : directEndpoint [13,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-50 : ℤ) := by
  decide +kernel

theorem fact3x86016x130730 : directEndpoint [13,2,2] [2,2,2,2,2,1,1,1,1,1,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact3x479232x522922 : directEndpoint [13,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-36 : ℤ) := by
  refine certified_endpoint [([11,2,2,1,1],-50),([13,1,1,1,1],-50),([13,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x119808x130730,fact3x126976x130730,fact3x86016x130730,by simp⟩

theorem fact3x118784x130730 : directEndpoint [13,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem fact3x348160x522922 : directEndpoint [13,2,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (171 : ℤ) := by
  refine certified_endpoint [([11,2,2,2],90),([13,2,1,1],-45),([13,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x87040x130730,fact3x118784x130730,fact3x86016x130730,by simp⟩

theorem fact3x1396736x2091690 : directEndpoint [13,2,2,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (567 : ℤ) := by
  refine certified_endpoint [([11,2,2,2,2],360),([13,2,2,1,1],-36),([13,2,2,2],171)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x349184x522922,fact3x479232x522922,fact3x348160x522922,by simp⟩

theorem fact3x507904x522922 : directEndpoint [15,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-60 : ℤ) := by
  decide +kernel

theorem fact3x344064x522922 : directEndpoint [15,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (45 : ℤ) := by
  decide +kernel

theorem fact3x1916928x2091690 : directEndpoint [15,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-21 : ℤ) := by
  refine certified_endpoint [([13,2,2,1,1],-36),([15,1,1,1,1],-60),([15,2,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x479232x522922,fact3x507904x522922,fact3x344064x522922,by simp⟩

theorem fact3x475136x522922 : directEndpoint [15,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (-64 : ℤ) := by
  decide +kernel

theorem fact3x1392640x2091690 : directEndpoint [15,2,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([13,2,2,2],171),([15,2,1,1],-64),([15,2,2],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x348160x522922,fact3x475136x522922,fact3x344064x522922,by simp⟩

theorem fact3x5586944x8366762 : directEndpoint [15,2,2,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (868 : ℤ) := by
  refine certified_endpoint [([13,2,2,2,2],567),([15,2,2,1,1],-21),([15,2,2,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1396736x2091690,fact3x1916928x2091690,fact3x1392640x2091690,by simp⟩

theorem fact3x458752x522922 : directEndpoint [17,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (9 : ℤ) := by
  decide +kernel

theorem fact3x2031616x2091690 : directEndpoint [17,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-69 : ℤ) := by
  refine certified_endpoint [([15,1,1,1,1],-60),([17,1,1],9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x507904x522922,fact3x458752x522922,by simp⟩

theorem fact3x327680x522922 : directEndpoint [17,2] [2,2,2,2,2,2,1,1,1,1,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact3x1376256x2091690 : directEndpoint [17,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([15,2,2],45),([17,1,1],9),([17,2],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x344064x522922,fact3x458752x522922,fact3x327680x522922,by simp⟩

theorem fact3x7667712x8366762 : directEndpoint [17,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-8 : ℤ) := by
  refine certified_endpoint [([15,2,2,1,1],-21),([17,1,1,1,1],-69),([17,2,2],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1916928x2091690,fact3x2031616x2091690,fact3x1376256x2091690,by simp⟩

theorem fact3x1900544x2091690 : directEndpoint [17,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (-84 : ℤ) := by
  decide +kernel

theorem fact3x5570560x8366762 : directEndpoint [17,2,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (420 : ℤ) := by
  refine certified_endpoint [([15,2,2,2],280),([17,2,1,1],-84),([17,2,2],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1392640x2091690,fact3x1900544x2091690,fact3x1376256x2091690,by simp⟩

theorem fact3x22347776x33467050 : directEndpoint [17,2,2,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1] = (1296 : ℤ) := by
  refine certified_endpoint [([15,2,2,2,2],868),([17,2,2,1,1],-8),([17,2,2,2],420)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x5586944x8366762,fact3x7667712x8366762,fact3x5570560x8366762,by simp⟩

theorem fact3x5456x6826 : directEndpoint [5,2,2,2,2] [2,2,2,2,2,2,1] = (45 : ℤ) := by
  decide +kernel

theorem fact3x7488x6826 : directEndpoint [7,2,2,1,1] [2,2,2,2,2,2,1] = (-45 : ℤ) := by
  decide +kernel

theorem fact3x5440x6826 : directEndpoint [7,2,2,2] [2,2,2,2,2,2,1] = (36 : ℤ) := by
  decide +kernel

theorem fact3x21824x27306 : directEndpoint [7,2,2,2,2] [2,2,2,2,2,2,2,1] = (126 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],45),([7,2,2,1,1],-45),([7,2,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x5456x6826,fact3x7488x6826,fact3x5440x6826,by simp⟩

theorem fact3x7936x6826 : directEndpoint [9,1,1,1,1] [2,2,2,2,2,2,1] = (15 : ℤ) := by
  decide +kernel

theorem fact3x5376x6826 : directEndpoint [9,2,2] [2,2,2,2,2,2,1] = (24 : ℤ) := by
  decide +kernel

theorem fact3x29952x27306 : directEndpoint [9,2,2,1,1] [2,2,2,2,2,2,2,1] = (-84 : ℤ) := by
  refine certified_endpoint [([7,2,2,1,1],-45),([9,1,1,1,1],15),([9,2,2],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x7488x6826,fact3x7936x6826,fact3x5376x6826,by simp⟩

theorem fact3x21760x27306 : directEndpoint [9,2,2,2] [2,2,2,2,2,2,2,1] = (70 : ℤ) := by
  decide +kernel

theorem fact3x87296x109226 : directEndpoint [9,2,2,2,2] [2,2,2,2,2,2,2,2,1] = (280 : ℤ) := by
  refine certified_endpoint [([7,2,2,2,2],126),([9,2,2,1,1],-84),([9,2,2,2],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x21824x27306,fact3x29952x27306,fact3x21760x27306,by simp⟩

theorem fact3x31744x27306 : directEndpoint [11,1,1,1,1] [2,2,2,2,2,2,2,1] = (21 : ℤ) := by
  decide +kernel

theorem fact3x21504x27306 : directEndpoint [11,2,2] [2,2,2,2,2,2,2,1] = (35 : ℤ) := by
  decide +kernel

theorem fact3x119808x109226 : directEndpoint [11,2,2,1,1] [2,2,2,2,2,2,2,2,1] = (-140 : ℤ) := by
  refine certified_endpoint [([9,2,2,1,1],-84),([11,1,1,1,1],21),([11,2,2],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x29952x27306,fact3x31744x27306,fact3x21504x27306,by simp⟩

theorem fact3x29696x27306 : directEndpoint [11,2,1,1] [2,2,2,2,2,2,2,1] = (-15 : ℤ) := by
  decide +kernel

theorem fact3x87040x109226 : directEndpoint [11,2,2,2] [2,2,2,2,2,2,2,2,1] = (120 : ℤ) := by
  refine certified_endpoint [([9,2,2,2],70),([11,2,1,1],-15),([11,2,2],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x21760x27306,fact3x29696x27306,fact3x21504x27306,by simp⟩

theorem fact3x349184x436906 : directEndpoint [11,2,2,2,2] [2,2,2,2,2,2,2,2,2,1] = (540 : ℤ) := by
  refine certified_endpoint [([9,2,2,2,2],280),([11,2,2,1,1],-140),([11,2,2,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x87296x109226,fact3x119808x109226,fact3x87040x109226,by simp⟩

theorem fact3x126976x109226 : directEndpoint [13,1,1,1,1] [2,2,2,2,2,2,2,2,1] = (28 : ℤ) := by
  decide +kernel

theorem fact3x86016x109226 : directEndpoint [13,2,2] [2,2,2,2,2,2,2,2,1] = (48 : ℤ) := by
  decide +kernel

theorem fact3x479232x436906 : directEndpoint [13,2,2,1,1] [2,2,2,2,2,2,2,2,2,1] = (-216 : ℤ) := by
  refine certified_endpoint [([11,2,2,1,1],-140),([13,1,1,1,1],28),([13,2,2],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x119808x109226,fact3x126976x109226,fact3x86016x109226,by simp⟩

theorem fact3x118784x109226 : directEndpoint [13,2,1,1] [2,2,2,2,2,2,2,2,1] = (-21 : ℤ) := by
  decide +kernel

theorem fact3x348160x436906 : directEndpoint [13,2,2,2] [2,2,2,2,2,2,2,2,2,1] = (189 : ℤ) := by
  refine certified_endpoint [([11,2,2,2],120),([13,2,1,1],-21),([13,2,2],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x87040x109226,fact3x118784x109226,fact3x86016x109226,by simp⟩

theorem fact3x1396736x1747626 : directEndpoint [13,2,2,2,2] [2,2,2,2,2,2,2,2,2,2,1] = (945 : ℤ) := by
  refine certified_endpoint [([11,2,2,2,2],540),([13,2,2,1,1],-216),([13,2,2,2],189)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x349184x436906,fact3x479232x436906,fact3x348160x436906,by simp⟩

theorem fact3x507904x436906 : directEndpoint [15,1,1,1,1] [2,2,2,2,2,2,2,2,2,1] = (36 : ℤ) := by
  decide +kernel

theorem fact3x344064x436906 : directEndpoint [15,2,2] [2,2,2,2,2,2,2,2,2,1] = (63 : ℤ) := by
  decide +kernel

theorem fact3x1916928x1747626 : directEndpoint [15,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,1] = (-315 : ℤ) := by
  refine certified_endpoint [([13,2,2,1,1],-216),([15,1,1,1,1],36),([15,2,2],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x479232x436906,fact3x507904x436906,fact3x344064x436906,by simp⟩

theorem fact3x475136x436906 : directEndpoint [15,2,1,1] [2,2,2,2,2,2,2,2,2,1] = (-28 : ℤ) := by
  decide +kernel

theorem fact3x1392640x1747626 : directEndpoint [15,2,2,2] [2,2,2,2,2,2,2,2,2,2,1] = (280 : ℤ) := by
  refine certified_endpoint [([13,2,2,2],189),([15,2,1,1],-28),([15,2,2],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x348160x436906,fact3x475136x436906,fact3x344064x436906,by simp⟩

theorem fact3x5586944x6990506 : directEndpoint [15,2,2,2,2] [2,2,2,2,2,2,2,2,2,2,2,1] = (1540 : ℤ) := by
  refine certified_endpoint [([13,2,2,2,2],945),([15,2,2,1,1],-315),([15,2,2,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1396736x1747626,fact3x1916928x1747626,fact3x1392640x1747626,by simp⟩

theorem fact3x458752x436906 : directEndpoint [17,1,1] [2,2,2,2,2,2,2,2,2,1] = (-9 : ℤ) := by
  decide +kernel

theorem fact3x2031616x1747626 : directEndpoint [17,1,1,1,1] [2,2,2,2,2,2,2,2,2,2,1] = (45 : ℤ) := by
  refine certified_endpoint [([15,1,1,1,1],36),([17,1,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x507904x436906,fact3x458752x436906,by simp⟩

theorem fact3x327680x436906 : directEndpoint [17,2] [2,2,2,2,2,2,2,2,2,1] = (8 : ℤ) := by
  decide +kernel

theorem fact3x1376256x1747626 : directEndpoint [17,2,2] [2,2,2,2,2,2,2,2,2,2,1] = (80 : ℤ) := by
  refine certified_endpoint [([15,2,2],63),([17,1,1],-9),([17,2],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x344064x436906,fact3x458752x436906,fact3x327680x436906,by simp⟩

theorem fact3x7667712x6990506 : directEndpoint [17,2,2,1,1] [2,2,2,2,2,2,2,2,2,2,2,1] = (-440 : ℤ) := by
  refine certified_endpoint [([15,2,2,1,1],-315),([17,1,1,1,1],45),([17,2,2],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1916928x1747626,fact3x2031616x1747626,fact3x1376256x1747626,by simp⟩

theorem fact3x1900544x1747626 : directEndpoint [17,2,1,1] [2,2,2,2,2,2,2,2,2,2,1] = (-36 : ℤ) := by
  decide +kernel

theorem fact3x5570560x6990506 : directEndpoint [17,2,2,2] [2,2,2,2,2,2,2,2,2,2,2,1] = (396 : ℤ) := by
  refine certified_endpoint [([15,2,2,2],280),([17,2,1,1],-36),([17,2,2],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1392640x1747626,fact3x1900544x1747626,fact3x1376256x1747626,by simp⟩

theorem fact3x22347776x27962026 : directEndpoint [17,2,2,2,2] [2,2,2,2,2,2,2,2,2,2,2,2,1] = (2376 : ℤ) := by
  refine certified_endpoint [([15,2,2,2,2],1540),([17,2,2,1,1],-440),([17,2,2,2],396)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x5586944x6990506,fact3x7667712x6990506,fact3x5570560x6990506,by simp⟩

theorem fact3x5456x8186 : directEndpoint [5,2,2,2,2] [2,2,1,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem fact3x7488x8186 : directEndpoint [7,2,2,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (-189 : ℤ) := by
  decide +kernel

theorem fact3x5440x8186 : directEndpoint [7,2,2,2] [2,2,1,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  decide +kernel

theorem fact3x21824x32746 : directEndpoint [7,2,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],-35),([7,2,2,1,1],-189),([7,2,2,2],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x5456x8186,fact3x7488x8186,fact3x5440x8186,by simp⟩

theorem fact3x7936x8186 : directEndpoint [9,1,1,1,1] [2,2,1,1,1,1,1,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem fact3x5376x8186 : directEndpoint [9,2,2] [2,2,1,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem fact3x29952x32746 : directEndpoint [9,2,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-324 : ℤ) := by
  refine certified_endpoint [([7,2,2,1,1],-189),([9,1,1,1,1],15),([9,2,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x7488x8186,fact3x7936x8186,fact3x5376x8186,by simp⟩

theorem fact3x21760x32746 : directEndpoint [9,2,2,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (-42 : ℤ) := by
  decide +kernel

theorem fact3x87296x130986 : directEndpoint [9,2,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (408 : ℤ) := by
  refine certified_endpoint [([7,2,2,2,2],126),([9,2,2,1,1],-324),([9,2,2,2],-42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x21824x32746,fact3x29952x32746,fact3x21760x32746,by simp⟩

theorem fact3x31744x32746 : directEndpoint [11,1,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (-11 : ℤ) := by
  decide +kernel

theorem fact3x21504x32746 : directEndpoint [11,2,2] [2,2,2,1,1,1,1,1,1,1,1,1] = (123 : ℤ) := by
  decide +kernel

theorem fact3x119808x130986 : directEndpoint [11,2,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-436 : ℤ) := by
  refine certified_endpoint [([9,2,2,1,1],-324),([11,1,1,1,1],-11),([11,2,2],123)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x29952x32746,fact3x31744x32746,fact3x21504x32746,by simp⟩

theorem fact3x29696x32746 : directEndpoint [11,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1] = (105 : ℤ) := by
  decide +kernel

theorem fact3x87040x130986 : directEndpoint [11,2,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-24 : ℤ) := by
  refine certified_endpoint [([9,2,2,2],-42),([11,2,1,1],105),([11,2,2],123)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x21760x32746,fact3x29696x32746,fact3x21504x32746,by simp⟩

theorem fact3x349184x523946 : directEndpoint [11,2,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (820 : ℤ) := by
  refine certified_endpoint [([9,2,2,2,2],408),([11,2,2,1,1],-436),([11,2,2,2],-24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x87296x130986,fact3x119808x130986,fact3x87040x130986,by simp⟩

theorem fact3x126976x130986 : directEndpoint [13,1,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (-36 : ℤ) := by
  decide +kernel

theorem fact3x86016x130986 : directEndpoint [13,2,2] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (128 : ℤ) := by
  decide +kernel

theorem fact3x479232x523946 : directEndpoint [13,2,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-528 : ℤ) := by
  refine certified_endpoint [([11,2,2,1,1],-436),([13,1,1,1,1],-36),([13,2,2],128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x119808x130986,fact3x126976x130986,fact3x86016x130986,by simp⟩

theorem fact3x118784x130986 : directEndpoint [13,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1] = (75 : ℤ) := by
  decide +kernel

theorem fact3x348160x523946 : directEndpoint [13,2,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (29 : ℤ) := by
  refine certified_endpoint [([11,2,2,2],-24),([13,2,1,1],75),([13,2,2],128)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x87040x130986,fact3x118784x130986,fact3x86016x130986,by simp⟩

theorem fact3x1396736x2095786 : directEndpoint [13,2,2,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (1377 : ℤ) := by
  refine certified_endpoint [([11,2,2,2,2],820),([13,2,2,1,1],-528),([13,2,2,2],29)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x349184x523946,fact3x479232x523946,fact3x348160x523946,by simp⟩

theorem fact3x507904x523946 : directEndpoint [15,1,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-60 : ℤ) := by
  decide +kernel

theorem fact3x344064x523946 : directEndpoint [15,2,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (135 : ℤ) := by
  decide +kernel

theorem fact3x1916928x2095786 : directEndpoint [15,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-603 : ℤ) := by
  refine certified_endpoint [([13,2,2,1,1],-528),([15,1,1,1,1],-60),([15,2,2],135)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x479232x523946,fact3x507904x523946,fact3x344064x523946,by simp⟩

theorem fact3x475136x523946 : directEndpoint [15,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (44 : ℤ) := by
  decide +kernel

theorem fact3x1392640x2095786 : directEndpoint [15,2,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([13,2,2,2],29),([15,2,1,1],44),([15,2,2],135)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x348160x523946,fact3x475136x523946,fact3x344064x523946,by simp⟩

theorem fact3x5586944x8383146 : directEndpoint [15,2,2,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (2100 : ℤ) := by
  refine certified_endpoint [([13,2,2,2,2],1377),([15,2,2,1,1],-603),([15,2,2,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1396736x2095786,fact3x1916928x2095786,fact3x1392640x2095786,by simp⟩

theorem fact3x458752x523946 : directEndpoint [17,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (23 : ℤ) := by
  decide +kernel

theorem fact3x2031616x2095786 : directEndpoint [17,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-83 : ℤ) := by
  refine certified_endpoint [([15,1,1,1,1],-60),([17,1,1],23)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x507904x523946,fact3x458752x523946,by simp⟩

theorem fact3x327680x523946 : directEndpoint [17,2] [2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (32 : ℤ) := by
  decide +kernel

theorem fact3x1376256x2095786 : directEndpoint [17,2,2] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (144 : ℤ) := by
  refine certified_endpoint [([15,2,2],135),([17,1,1],23),([17,2],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x344064x523946,fact3x458752x523946,fact3x327680x523946,by simp⟩

theorem fact3x7667712x8383146 : directEndpoint [17,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (-664 : ℤ) := by
  refine certified_endpoint [([15,2,2,1,1],-603),([17,1,1,1,1],-83),([17,2,2],144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1916928x2095786,fact3x2031616x2095786,fact3x1376256x2095786,by simp⟩

theorem fact3x1900544x2095786 : directEndpoint [17,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (12 : ℤ) := by
  decide +kernel

theorem fact3x5570560x8383146 : directEndpoint [17,2,2,2] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([15,2,2,2],120),([17,2,1,1],12),([17,2,2],144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x1392640x2095786,fact3x1900544x2095786,fact3x1376256x2095786,by simp⟩

theorem fact3x22347776x33532586 : directEndpoint [17,2,2,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1] = (3016 : ℤ) := by
  refine certified_endpoint [([15,2,2,2,2],2100),([17,2,2,1,1],-664),([17,2,2,2],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x5586944x8383146,fact3x7667712x8383146,fact3x5570560x8383146,by simp⟩

private theorem ready29 : reuseEndpoint [(([17,2,2,2,2],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1]),936),(([17,2,2,2,2],[2,2,2,2,2,2,2,2,2,2,2,1,1,1]),1584),(([17,2,2,2,2],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1]),1296),(([17,2,2,2,2],[2,2,2,2,2,2,2,2,2,2,2,2,1]),2376),(([17,2,2,2,2],[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1]),3016)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact3x22347776x33204906,fact3x22347776x32156330,fact3x22347776x33467050,fact3x22347776x27962026,fact3x22347776x33532586,by simp⟩
def rows20 : List (List ℕ) := [[4,4,3,3,2,2,2,2,1,1,1],[4,4,3,3,2,2,2,2,2,1],[4,4,3,3,3,1,1,1,1,1,1,1,1],[4,4,3,3,3,2,1,1,1,1,1,1],[4,4,3,3,3,2,2,1,1,1,1],[4,4,3,3,3,2,2,2,1,1],[4,4,3,3,3,2,2,2,2],[4,4,3,3,3,3,1,1,1,1,1],[4,4,3,3,3,3,2,1,1,1],[4,4,3,3,3,3,2,2,1],[4,4,3,3,3,3,3,1,1],[4,4,3,3,3,3,3,2],[4,4,4,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,4,4,2,1,1,1,1,1,1,1,1,1,1,1],[4,4,4,2,2,1,1,1,1,1,1,1,1,1],[4,4,4,2,2,2,1,1,1,1,1,1,1]]
theorem src20 : rows20.all sourceCheck = true := by decide +kernel
theorem norm20 : (rows20.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos20 : (rows20.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg20 : (rows20.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg20 : rows20.all targetCheck = true := by
  unfold targetCheck
  rw [←ready20]
  decide +kernel

def rows21 : List (List ℕ) := [[4,4,4,2,2,2,2,1,1,1,1,1],[4,4,4,2,2,2,2,2,1,1,1],[4,4,4,2,2,2,2,2,2,1],[4,4,4,3,1,1,1,1,1,1,1,1,1,1],[4,4,4,3,2,1,1,1,1,1,1,1,1],[4,4,4,3,2,2,1,1,1,1,1,1],[4,4,4,3,2,2,2,1,1,1,1],[4,4,4,3,2,2,2,2,1,1],[4,4,4,3,2,2,2,2,2],[4,4,4,3,3,1,1,1,1,1,1,1],[4,4,4,3,3,2,1,1,1,1,1],[4,4,4,3,3,2,2,1,1,1],[4,4,4,3,3,2,2,2,1],[4,4,4,3,3,3,1,1,1,1],[4,4,4,3,3,3,2,1,1],[4,4,4,3,3,3,2,2]]
theorem src21 : rows21.all sourceCheck = true := by decide +kernel
theorem norm21 : (rows21.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos21 : (rows21.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg21 : (rows21.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg21 : rows21.all targetCheck = true := by decide +kernel

def rows22 : List (List ℕ) := [[4,4,4,3,3,3,3,1],[4,4,4,4,1,1,1,1,1,1,1,1,1],[4,4,4,4,2,1,1,1,1,1,1,1],[4,4,4,4,2,2,1,1,1,1,1],[4,4,4,4,2,2,2,1,1,1],[4,4,4,4,2,2,2,2,1],[4,4,4,4,3,1,1,1,1,1,1],[4,4,4,4,3,2,1,1,1,1],[4,4,4,4,3,2,2,1,1],[4,4,4,4,3,2,2,2],[4,4,4,4,3,3,1,1,1],[4,4,4,4,3,3,2,1],[4,4,4,4,3,3,3],[4,4,4,4,4,1,1,1,1,1],[4,4,4,4,4,2,1,1,1],[4,4,4,4,4,2,2,1]]
theorem src22 : rows22.all sourceCheck = true := by decide +kernel
theorem norm22 : (rows22.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos22 : (rows22.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg22 : (rows22.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg22 : rows22.all targetCheck = true := by decide +kernel

def rows23 : List (List ℕ) := [[4,4,4,4,4,3,1,1],[4,4,4,4,4,3,2],[4,4,4,4,4,4,1],[5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,2,1,1,1,1,1,1,1,1],[5,2,2,2,2,2,2,2,1,1,1,1,1,1],[5,2,2,2,2,2,2,2,2,1,1,1,1],[5,2,2,2,2,2,2,2,2,2,1,1],[5,2,2,2,2,2,2,2,2,2,2],[5,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src23 : rows23.all sourceCheck = true := by decide +kernel
theorem norm23 : (rows23.map (sourceTerm 25 X)).sum = (301006381919114782310400 : ℤ) := by decide +kernel
theorem pos23 : (rows23.map (finiteEnergyTerm 25 X true)).sum = (5029645224573676080954236455826227200 : ℤ) := by decide +kernel
theorem neg23 : (rows23.map (finiteEnergyTerm 25 X false)).sum = (5029643361387247864646248168213708800 : ℤ) := by decide +kernel
theorem trg23 : rows23.all targetCheck = true := by decide +kernel

def rows24 : List (List ℕ) := [[5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,1,1,1,1,1,1,1,1,1],[5,3,2,2,2,2,2,1,1,1,1,1,1,1],[5,3,2,2,2,2,2,2,1,1,1,1,1],[5,3,2,2,2,2,2,2,2,1,1,1],[5,3,2,2,2,2,2,2,2,2,1],[5,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,1,1,1,1,1,1,1,1,1,1],[5,3,3,2,2,2,1,1,1,1,1,1,1,1],[5,3,3,2,2,2,2,1,1,1,1,1,1],[5,3,3,2,2,2,2,2,1,1,1,1],[5,3,3,2,2,2,2,2,2,1,1],[5,3,3,2,2,2,2,2,2,2],[5,3,3,3,1,1,1,1,1,1,1,1,1,1,1]]
theorem src24 : rows24.all sourceCheck = true := by
  simp only [rows24,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass33543312,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm24 : (rows24.map (sourceTerm 25 X)).sum = (316745105973719334912000 : ℤ) := by decide +kernel
theorem pos24 : (rows24.map (finiteEnergyTerm 25 X true)).sum = (20628530017372386811065780928512000 : ℤ) := by decide +kernel
theorem neg24 : (rows24.map (finiteEnergyTerm 25 X false)).sum = (20627825188336181791687578746880000 : ℤ) := by decide +kernel
theorem trg24 : rows24.all targetCheck = true := by decide +kernel

def rows25 : List (List ℕ) := [[5,3,3,3,2,1,1,1,1,1,1,1,1,1],[5,3,3,3,2,2,1,1,1,1,1,1,1],[5,3,3,3,2,2,2,1,1,1,1,1],[5,3,3,3,2,2,2,2,1,1,1],[5,3,3,3,2,2,2,2,2,1],[5,3,3,3,3,1,1,1,1,1,1,1,1],[5,3,3,3,3,2,1,1,1,1,1,1],[5,3,3,3,3,2,2,1,1,1,1],[5,3,3,3,3,2,2,2,1,1],[5,3,3,3,3,2,2,2,2],[5,3,3,3,3,3,1,1,1,1,1],[5,3,3,3,3,3,2,1,1,1],[5,3,3,3,3,3,2,2,1],[5,3,3,3,3,3,3,1,1],[5,3,3,3,3,3,3,2],[5,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src25 : rows25.all sourceCheck = true := by decide +kernel
theorem norm25 : (rows25.map (sourceTerm 25 X)).sum = (820553042057081389056000 : ℤ) := by decide +kernel
theorem pos25 : (rows25.map (finiteEnergyTerm 25 X true)).sum = (264121957317992068635269529600 : ℤ) := by decide +kernel
theorem neg25 : (rows25.map (finiteEnergyTerm 25 X false)).sum = (264881226836691874062375321600 : ℤ) := by decide +kernel
theorem trg25 : rows25.all targetCheck = true := by decide +kernel

def rows26 : List (List ℕ) := [[5,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,1,1,1,1,1,1,1,1,1,1],[5,4,2,2,2,2,1,1,1,1,1,1,1,1],[5,4,2,2,2,2,2,1,1,1,1,1,1],[5,4,2,2,2,2,2,2,1,1,1,1],[5,4,2,2,2,2,2,2,2,1,1],[5,4,2,2,2,2,2,2,2,2],[5,4,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,3,2,1,1,1,1,1,1,1,1,1,1,1],[5,4,3,2,2,1,1,1,1,1,1,1,1,1],[5,4,3,2,2,2,1,1,1,1,1,1,1],[5,4,3,2,2,2,2,1,1,1,1,1],[5,4,3,2,2,2,2,2,1,1,1],[5,4,3,2,2,2,2,2,2,1],[5,4,3,3,1,1,1,1,1,1,1,1,1,1]]
theorem src26 : rows26.all sourceCheck = true := by decide +kernel
theorem norm26 : (rows26.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos26 : (rows26.map (finiteEnergyTerm 25 X true)).sum = (19908247806522053802753785856000 : ℤ) := by decide +kernel
theorem neg26 : (rows26.map (finiteEnergyTerm 25 X false)).sum = (19908247806522053802753785856000 : ℤ) := by decide +kernel
theorem trg26 : rows26.all targetCheck = true := by
  unfold targetCheck
  rw [←ready26]
  decide +kernel

def rows27 : List (List ℕ) := [[5,4,3,3,2,1,1,1,1,1,1,1,1],[5,4,3,3,2,2,1,1,1,1,1,1],[5,4,3,3,2,2,2,1,1,1,1],[5,4,3,3,2,2,2,2,1,1],[5,4,3,3,2,2,2,2,2],[5,4,3,3,3,1,1,1,1,1,1,1],[5,4,3,3,3,2,1,1,1,1,1],[5,4,3,3,3,2,2,1,1,1],[5,4,3,3,3,2,2,2,1],[5,4,3,3,3,3,1,1,1,1],[5,4,3,3,3,3,2,1,1],[5,4,3,3,3,3,2,2],[5,4,3,3,3,3,3,1],[5,4,4,1,1,1,1,1,1,1,1,1,1,1,1],[5,4,4,2,1,1,1,1,1,1,1,1,1,1],[5,4,4,2,2,1,1,1,1,1,1,1,1]]
theorem src27 : rows27.all sourceCheck = true := by decide +kernel
theorem norm27 : (rows27.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos27 : (rows27.map (finiteEnergyTerm 25 X true)).sum = (2046891740520634310983680000 : ℤ) := by decide +kernel
theorem neg27 : (rows27.map (finiteEnergyTerm 25 X false)).sum = (2046891740520634310983680000 : ℤ) := by decide +kernel
theorem trg27 : rows27.all targetCheck = true := by decide +kernel

def rows28 : List (List ℕ) := [[5,4,4,2,2,2,1,1,1,1,1,1],[5,4,4,2,2,2,2,1,1,1,1],[5,4,4,2,2,2,2,2,1,1],[5,4,4,2,2,2,2,2,2],[5,4,4,3,1,1,1,1,1,1,1,1,1],[5,4,4,3,2,1,1,1,1,1,1,1],[5,4,4,3,2,2,1,1,1,1,1],[5,4,4,3,2,2,2,1,1,1],[5,4,4,3,2,2,2,2,1],[5,4,4,3,3,1,1,1,1,1,1],[5,4,4,3,3,2,1,1,1,1],[5,4,4,3,3,2,2,1,1],[5,4,4,3,3,2,2,2],[5,4,4,3,3,3,1,1,1],[5,4,4,3,3,3,2,1],[5,4,4,3,3,3,3]]
theorem src28 : rows28.all sourceCheck = true := by decide +kernel
theorem norm28 : (rows28.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos28 : (rows28.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg28 : (rows28.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg28 : rows28.all targetCheck = true := by decide +kernel

def rows29 : List (List ℕ) := [[5,4,4,4,1,1,1,1,1,1,1,1],[5,4,4,4,2,1,1,1,1,1,1],[5,4,4,4,2,2,1,1,1,1],[5,4,4,4,2,2,2,1,1],[5,4,4,4,2,2,2,2],[5,4,4,4,3,1,1,1,1,1],[5,4,4,4,3,2,1,1,1],[5,4,4,4,3,2,2,1],[5,4,4,4,3,3,1,1],[5,4,4,4,3,3,2],[5,4,4,4,4,1,1,1,1],[5,4,4,4,4,2,1,1],[5,4,4,4,4,2,2],[5,4,4,4,4,3,1],[5,4,4,4,4,4],[5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src29 : rows29.all sourceCheck = true := by decide +kernel
theorem norm29 : (rows29.map (sourceTerm 25 X)).sum = (1050999936868417536000 : ℤ) := by decide +kernel
theorem pos29 : (rows29.map (finiteEnergyTerm 25 X true)).sum = (4656035325851746159942434816000 : ℤ) := by decide +kernel
theorem neg29 : (rows29.map (finiteEnergyTerm 25 X false)).sum = (4656315144074938007427219456000 : ℤ) := by decide +kernel
theorem trg29 : rows29.all targetCheck = true := by
  unfold targetCheck
  rw [←ready29]
  decide +kernel

def rows30 : List (List ℕ) := [[5,5,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[5,5,2,2,1,1,1,1,1,1,1,1,1,1,1],[5,5,2,2,2,1,1,1,1,1,1,1,1,1],[5,5,2,2,2,2,1,1,1,1,1,1,1],[5,5,2,2,2,2,2,1,1,1,1,1],[5,5,2,2,2,2,2,2,1,1,1],[5,5,2,2,2,2,2,2,2,1],[5,5,3,1,1,1,1,1,1,1,1,1,1,1,1],[5,5,3,2,1,1,1,1,1,1,1,1,1,1],[5,5,3,2,2,1,1,1,1,1,1,1,1],[5,5,3,2,2,2,1,1,1,1,1,1],[5,5,3,2,2,2,2,1,1,1,1],[5,5,3,2,2,2,2,2,1,1],[5,5,3,2,2,2,2,2,2],[5,5,3,3,1,1,1,1,1,1,1,1,1],[5,5,3,3,2,1,1,1,1,1,1,1]]
theorem src30 : rows30.all sourceCheck = true := by decide +kernel
theorem norm30 : (rows30.map (sourceTerm 25 X)).sum = (507618821431372441190400 : ℤ) := by decide +kernel
theorem pos30 : (rows30.map (finiteEnergyTerm 25 X true)).sum = (6579176961900256055061066547200 : ℤ) := by decide +kernel
theorem neg30 : (rows30.map (finiteEnergyTerm 25 X false)).sum = (6608315953647531820130815180800 : ℤ) := by decide +kernel
theorem trg30 : rows30.all targetCheck = true := by decide +kernel

def rows31 : List (List ℕ) := [[5,5,3,3,2,2,1,1,1,1,1],[5,5,3,3,2,2,2,1,1,1],[5,5,3,3,2,2,2,2,1],[5,5,3,3,3,1,1,1,1,1,1],[5,5,3,3,3,2,1,1,1,1],[5,5,3,3,3,2,2,1,1],[5,5,3,3,3,2,2,2],[5,5,3,3,3,3,1,1,1],[5,5,3,3,3,3,2,1],[5,5,3,3,3,3,3],[5,5,4,1,1,1,1,1,1,1,1,1,1,1],[5,5,4,2,1,1,1,1,1,1,1,1,1],[5,5,4,2,2,1,1,1,1,1,1,1],[5,5,4,2,2,2,1,1,1,1,1],[5,5,4,2,2,2,2,1,1,1],[5,5,4,2,2,2,2,2,1]]
theorem src31 : rows31.all sourceCheck = true := by decide +kernel
theorem norm31 : (rows31.map (sourceTerm 25 X)).sum = (359502613020741206016000 : ℤ) := by decide +kernel
theorem pos31 : (rows31.map (finiteEnergyTerm 25 X true)).sum = (6165741222923062465894809600 : ℤ) := by decide +kernel
theorem neg31 : (rows31.map (finiteEnergyTerm 25 X false)).sum = (5711329920064845581490585600 : ℤ) := by decide +kernel
theorem trg31 : rows31.all targetCheck = true := by decide +kernel

def rows32 : List (List ℕ) := [[5,5,4,3,1,1,1,1,1,1,1,1],[5,5,4,3,2,1,1,1,1,1,1],[5,5,4,3,2,2,1,1,1,1],[5,5,4,3,2,2,2,1,1],[5,5,4,3,2,2,2,2],[5,5,4,3,3,1,1,1,1,1],[5,5,4,3,3,2,1,1,1],[5,5,4,3,3,2,2,1],[5,5,4,3,3,3,1,1],[5,5,4,3,3,3,2],[5,5,4,4,1,1,1,1,1,1,1],[5,5,4,4,2,1,1,1,1,1],[5,5,4,4,2,2,1,1,1],[5,5,4,4,2,2,2,1],[5,5,4,4,3,1,1,1,1],[5,5,4,4,3,2,1,1]]
theorem src32 : rows32.all sourceCheck = true := by decide +kernel
theorem norm32 : (rows32.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos32 : (rows32.map (finiteEnergyTerm 25 X true)).sum = (517963894656117264875520000 : ℤ) := by decide +kernel
theorem neg32 : (rows32.map (finiteEnergyTerm 25 X false)).sum = (517963894656117264875520000 : ℤ) := by decide +kernel
theorem trg32 : rows32.all targetCheck = true := by decide +kernel

def rows33 : List (List ℕ) := [[5,5,4,4,3,2,2],[5,5,4,4,3,3,1],[5,5,4,4,4,1,1,1],[5,5,4,4,4,2,1],[5,5,4,4,4,3],[5,5,5,1,1,1,1,1,1,1,1,1,1],[5,5,5,2,1,1,1,1,1,1,1,1],[5,5,5,2,2,1,1,1,1,1,1],[5,5,5,2,2,2,1,1,1,1],[5,5,5,2,2,2,2,1,1],[5,5,5,2,2,2,2,2],[5,5,5,3,1,1,1,1,1,1,1],[5,5,5,3,2,1,1,1,1,1],[5,5,5,3,2,2,1,1,1],[5,5,5,3,2,2,2,1],[5,5,5,3,3,1,1,1,1]]
theorem src33 : rows33.all sourceCheck = true := by decide +kernel
theorem norm33 : (rows33.map (sourceTerm 25 X)).sum = (485065903915891320422400 : ℤ) := by decide +kernel
theorem pos33 : (rows33.map (finiteEnergyTerm 25 X true)).sum = (83236185345316784856838963200 : ℤ) := by decide +kernel
theorem neg33 : (rows33.map (finiteEnergyTerm 25 X false)).sum = (84493577015753025133530316800 : ℤ) := by decide +kernel
theorem trg33 : rows33.all targetCheck = true := by decide +kernel

def rows34 : List (List ℕ) := [[5,5,5,3,3,2,1,1],[5,5,5,3,3,2,2],[5,5,5,3,3,3,1],[5,5,5,4,1,1,1,1,1,1],[5,5,5,4,2,1,1,1,1],[5,5,5,4,2,2,1,1],[5,5,5,4,2,2,2],[5,5,5,4,3,1,1,1],[5,5,5,4,3,2,1],[5,5,5,4,3,3],[5,5,5,4,4,1,1],[5,5,5,4,4,2],[5,5,5,5,1,1,1,1,1],[5,5,5,5,2,1,1,1],[5,5,5,5,2,2,1],[5,5,5,5,3,1,1]]
theorem src34 : rows34.all sourceCheck = true := by decide +kernel
theorem norm34 : (rows34.map (sourceTerm 25 X)).sum = (498197087021356705382400 : ℤ) := by decide +kernel
theorem pos34 : (rows34.map (finiteEnergyTerm 25 X true)).sum = (1057984937904250361688883200 : ℤ) := by decide +kernel
theorem neg34 : (rows34.map (finiteEnergyTerm 25 X false)).sum = (1192818027020465808919756800 : ℤ) := by decide +kernel
theorem trg34 : rows34.all targetCheck = true := by decide +kernel

def rows35 : List (List ℕ) := [[5,5,5,5,3,2],[5,5,5,5,4,1],[5,5,5,5,5],[6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[6,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[6,2,2,2,2,2,2,1,1,1,1,1,1,1],[6,2,2,2,2,2,2,2,1,1,1,1,1],[6,2,2,2,2,2,2,2,2,1,1,1],[6,2,2,2,2,2,2,2,2,2,1],[6,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src35 : rows35.all sourceCheck = true := by decide +kernel
theorem norm35 : (rows35.map (sourceTerm 25 X)).sum = (66181162851545540198400 : ℤ) := by decide +kernel
theorem pos35 : (rows35.map (finiteEnergyTerm 25 X true)).sum = (1935130093913159286825441401241600 : ℤ) := by decide +kernel
theorem neg35 : (rows35.map (finiteEnergyTerm 25 X false)).sum = (1935130104502145343072727832985600 : ℤ) := by decide +kernel
theorem trg35 : rows35.all targetCheck = true := by decide +kernel

def rows36 : List (List ℕ) := [[6,3,2,2,2,1,1,1,1,1,1,1,1,1,1],[6,3,2,2,2,2,1,1,1,1,1,1,1,1],[6,3,2,2,2,2,2,1,1,1,1,1,1],[6,3,2,2,2,2,2,2,1,1,1,1],[6,3,2,2,2,2,2,2,2,1,1],[6,3,2,2,2,2,2,2,2,2],[6,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,3,3,2,1,1,1,1,1,1,1,1,1,1,1],[6,3,3,2,2,1,1,1,1,1,1,1,1,1],[6,3,3,2,2,2,1,1,1,1,1,1,1],[6,3,3,2,2,2,2,1,1,1,1,1],[6,3,3,2,2,2,2,2,1,1,1],[6,3,3,2,2,2,2,2,2,1],[6,3,3,3,1,1,1,1,1,1,1,1,1,1],[6,3,3,3,2,1,1,1,1,1,1,1,1],[6,3,3,3,2,2,1,1,1,1,1,1]]
theorem src36 : rows36.all sourceCheck = true := by decide +kernel
theorem norm36 : (rows36.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos36 : (rows36.map (finiteEnergyTerm 25 X true)).sum = (22557156000722363415464509440000 : ℤ) := by decide +kernel
theorem neg36 : (rows36.map (finiteEnergyTerm 25 X false)).sum = (22557156000722363415464509440000 : ℤ) := by decide +kernel
theorem trg36 : rows36.all targetCheck = true := by decide +kernel

def rows37 : List (List ℕ) := [[6,3,3,3,2,2,2,1,1,1,1],[6,3,3,3,2,2,2,2,1,1],[6,3,3,3,2,2,2,2,2],[6,3,3,3,3,1,1,1,1,1,1,1],[6,3,3,3,3,2,1,1,1,1,1],[6,3,3,3,3,2,2,1,1,1],[6,3,3,3,3,2,2,2,1],[6,3,3,3,3,3,1,1,1,1],[6,3,3,3,3,3,2,1,1],[6,3,3,3,3,3,2,2],[6,3,3,3,3,3,3,1],[6,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,2,2,1,1,1,1,1,1,1,1,1,1,1],[6,4,2,2,2,1,1,1,1,1,1,1,1,1],[6,4,2,2,2,2,1,1,1,1,1,1,1]]
theorem src37 : rows37.all sourceCheck = true := by decide +kernel
theorem norm37 : (rows37.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos37 : (rows37.map (finiteEnergyTerm 25 X true)).sum = (548329667216676518029688832000 : ℤ) := by decide +kernel
theorem neg37 : (rows37.map (finiteEnergyTerm 25 X false)).sum = (548329667216676518029688832000 : ℤ) := by decide +kernel
theorem trg37 : rows37.all targetCheck = true := by decide +kernel

def rows38 : List (List ℕ) := [[6,4,2,2,2,2,2,1,1,1,1,1],[6,4,2,2,2,2,2,2,1,1,1],[6,4,2,2,2,2,2,2,2,1],[6,4,3,1,1,1,1,1,1,1,1,1,1,1,1],[6,4,3,2,1,1,1,1,1,1,1,1,1,1],[6,4,3,2,2,1,1,1,1,1,1,1,1],[6,4,3,2,2,2,1,1,1,1,1,1],[6,4,3,2,2,2,2,1,1,1,1],[6,4,3,2,2,2,2,2,1,1],[6,4,3,2,2,2,2,2,2],[6,4,3,3,1,1,1,1,1,1,1,1,1],[6,4,3,3,2,1,1,1,1,1,1,1],[6,4,3,3,2,2,1,1,1,1,1],[6,4,3,3,2,2,2,1,1,1],[6,4,3,3,2,2,2,2,1],[6,4,3,3,3,1,1,1,1,1,1]]
theorem src38 : rows38.all sourceCheck = true := by decide +kernel
theorem norm38 : (rows38.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos38 : (rows38.map (finiteEnergyTerm 25 X true)).sum = (6576260859303217628845178880000 : ℤ) := by decide +kernel
theorem neg38 : (rows38.map (finiteEnergyTerm 25 X false)).sum = (6576260859303217628845178880000 : ℤ) := by decide +kernel
theorem trg38 : rows38.all targetCheck = true := by decide +kernel

def rows39 : List (List ℕ) := [[6,4,3,3,3,2,1,1,1,1],[6,4,3,3,3,2,2,1,1],[6,4,3,3,3,2,2,2],[6,4,3,3,3,3,1,1,1],[6,4,3,3,3,3,2,1],[6,4,3,3,3,3,3],[6,4,4,1,1,1,1,1,1,1,1,1,1,1],[6,4,4,2,1,1,1,1,1,1,1,1,1],[6,4,4,2,2,1,1,1,1,1,1,1],[6,4,4,2,2,2,1,1,1,1,1],[6,4,4,2,2,2,2,1,1,1],[6,4,4,2,2,2,2,2,1],[6,4,4,3,1,1,1,1,1,1,1,1],[6,4,4,3,2,1,1,1,1,1,1],[6,4,4,3,2,2,1,1,1,1],[6,4,4,3,2,2,2,1,1]]
theorem src39 : rows39.all sourceCheck = true := by decide +kernel
theorem norm39 : (rows39.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos39 : (rows39.map (finiteEnergyTerm 25 X true)).sum = (799462092402500567040000000 : ℤ) := by decide +kernel
theorem neg39 : (rows39.map (finiteEnergyTerm 25 X false)).sum = (799462092402500567040000000 : ℤ) := by decide +kernel
theorem trg39 : rows39.all targetCheck = true := by decide +kernel


#print axioms trg39
end
end KiwiLean.S0047.FiniteAtlas25
