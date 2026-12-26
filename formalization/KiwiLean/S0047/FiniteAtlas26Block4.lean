import KiwiLean.S0047.FiniteAtlas26Tree12
import KiwiLean.S0047.FiniteEndpointFacts
import KiwiLean.S0047.FiniteAtlas26Data
namespace KiwiLean.S0047.FiniteAtlas26
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


theorem fact4x57408x64170 : directEndpoint [7,7,1,1] [2,2,2,2,2,2,1,1,1,1] = (-16 : ℤ) := by
  decide +kernel

theorem fact4x57600x64170 : directEndpoint [9,5,1,1] [2,2,2,2,2,2,1,1,1,1] = (-100 : ℤ) := by
  decide +kernel

theorem fact4x33024x64170 : directEndpoint [9,7] [2,2,2,2,2,2,1,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem fact4x229632x256682 : directEndpoint [9,7,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([7,7,1,1],-16),([9,5,1,1],-100),([9,7],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57408x64170,fact4x57600x64170,fact4x33024x64170,by simp⟩

theorem fact4x58368x64170 : directEndpoint [11,3,1,1] [2,2,2,2,2,2,1,1,1,1] = (-72 : ℤ) := by
  decide +kernel

theorem fact4x33792x64170 : directEndpoint [11,5] [2,2,2,2,2,2,1,1,1,1] = (32 : ℤ) := by
  decide +kernel

theorem fact4x230400x256682 : directEndpoint [11,5,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-204 : ℤ) := by
  refine certified_endpoint [([9,5,1,1],-100),([11,3,1,1],-72),([11,5],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57600x64170,fact4x58368x64170,fact4x33792x64170,by simp⟩

theorem fact4x132096x256682 : directEndpoint [11,7] [2,2,2,2,2,2,2,1,1,1,1] = (56 : ℤ) := by
  decide +kernel

theorem fact4x918528x1026730 : directEndpoint [11,7,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-400 : ℤ) := by
  refine certified_endpoint [([9,7,1,1],-140),([11,5,1,1],-204),([11,7],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229632x256682,fact4x230400x256682,fact4x132096x256682,by simp⟩

theorem fact4x61440x64170 : directEndpoint [13,1,1,1] [2,2,2,2,2,2,1,1,1,1] = (-17 : ℤ) := by
  decide +kernel

theorem fact4x36864x64170 : directEndpoint [13,3] [2,2,2,2,2,2,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem fact4x233472x256682 : directEndpoint [13,3,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-105 : ℤ) := by
  refine certified_endpoint [([11,3,1,1],-72),([13,1,1,1],-17),([13,3],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x58368x64170,fact4x61440x64170,fact4x36864x64170,by simp⟩

theorem fact4x135168x256682 : directEndpoint [13,5] [2,2,2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  decide +kernel

theorem fact4x921600x1026730 : directEndpoint [13,5,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-357 : ℤ) := by
  refine certified_endpoint [([11,5,1,1],-204),([13,3,1,1],-105),([13,5],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x230400x256682,fact4x233472x256682,fact4x135168x256682,by simp⟩

theorem fact4x528384x1026730 : directEndpoint [13,7] [2,2,2,2,2,2,2,2,1,1,1,1] = (104 : ℤ) := by
  decide +kernel

theorem fact4x3674112x4106922 : directEndpoint [13,7,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-861 : ℤ) := by
  refine certified_endpoint [([11,7,1,1],-400),([13,5,1,1],-357),([13,7],104)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x918528x1026730,fact4x921600x1026730,fact4x528384x1026730,by simp⟩

theorem fact4x245760x256682 : directEndpoint [15,1,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact4x147456x256682 : directEndpoint [15,3] [2,2,2,2,2,2,2,1,1,1,1] = (19 : ℤ) := by
  decide +kernel

theorem fact4x933888x1026730 : directEndpoint [15,3,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-144 : ℤ) := by
  refine certified_endpoint [([13,3,1,1],-105),([15,1,1,1],-20),([15,3],19)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x233472x256682,fact4x245760x256682,fact4x147456x256682,by simp⟩

theorem fact4x540672x1026730 : directEndpoint [15,5] [2,2,2,2,2,2,2,2,1,1,1,1] = (67 : ℤ) := by
  decide +kernel

theorem fact4x3686400x4106922 : directEndpoint [15,5,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-568 : ℤ) := by
  refine certified_endpoint [([13,5,1,1],-357),([15,3,1,1],-144),([15,5],67)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x921600x1026730,fact4x933888x1026730,fact4x540672x1026730,by simp⟩

theorem fact4x2113536x4106922 : directEndpoint [15,7] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (171 : ℤ) := by
  refine certified_endpoint [([13,7],104),([15,5],67)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x528384x1026730,fact4x540672x1026730,by simp⟩

theorem fact4x14696448x16427690 : directEndpoint [15,7,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-1600 : ℤ) := by
  refine certified_endpoint [([13,7,1,1],-861),([15,5,1,1],-568),([15,7],171)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3674112x4106922,fact4x3686400x4106922,fact4x2113536x4106922,by simp⟩

theorem fact4x983040x1026730 : directEndpoint [17,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-23 : ℤ) := by
  decide +kernel

theorem fact4x589824x1026730 : directEndpoint [17,3] [2,2,2,2,2,2,2,2,1,1,1,1] = (22 : ℤ) := by
  decide +kernel

theorem fact4x3735552x4106922 : directEndpoint [17,3,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-189 : ℤ) := by
  refine certified_endpoint [([15,3,1,1],-144),([17,1,1,1],-23),([17,3],22)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x933888x1026730,fact4x983040x1026730,fact4x589824x1026730,by simp⟩

theorem fact4x2162688x4106922 : directEndpoint [17,5] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (89 : ℤ) := by
  decide +kernel

theorem fact4x14745600x16427690 : directEndpoint [17,5,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-846 : ℤ) := by
  refine certified_endpoint [([15,5,1,1],-568),([17,3,1,1],-189),([17,5],89)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3686400x4106922,fact4x3735552x4106922,fact4x2162688x4106922,by simp⟩

theorem fact4x8454144x16427690 : directEndpoint [17,7] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (260 : ℤ) := by
  refine certified_endpoint [([15,7],171),([17,5],89)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2113536x4106922,fact4x2162688x4106922,by simp⟩

theorem fact4x58785792x65710762 : directEndpoint [17,7,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-2706 : ℤ) := by
  refine certified_endpoint [([15,7,1,1],-1600),([17,5,1,1],-846),([17,7],260)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14696448x16427690,fact4x14745600x16427690,fact4x8454144x16427690,by simp⟩

theorem fact4x57408x65194 : directEndpoint [7,7,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-56 : ℤ) := by
  decide +kernel

theorem fact4x57600x65194 : directEndpoint [9,5,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-150 : ℤ) := by
  decide +kernel

theorem fact4x33024x65194 : directEndpoint [9,7] [2,2,2,2,2,1,1,1,1,1,1] = (54 : ℤ) := by
  decide +kernel

theorem fact4x229632x260778 : directEndpoint [9,7,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-260 : ℤ) := by
  refine certified_endpoint [([7,7,1,1],-56),([9,5,1,1],-150),([9,7],54)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57408x65194,fact4x57600x65194,fact4x33024x65194,by simp⟩

theorem fact4x58368x65194 : directEndpoint [11,3,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-84 : ℤ) := by
  decide +kernel

theorem fact4x33792x65194 : directEndpoint [11,5] [2,2,2,2,2,1,1,1,1,1,1] = (66 : ℤ) := by
  decide +kernel

theorem fact4x230400x260778 : directEndpoint [11,5,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-300 : ℤ) := by
  refine certified_endpoint [([9,5,1,1],-150),([11,3,1,1],-84),([11,5],66)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57600x65194,fact4x58368x65194,fact4x33792x65194,by simp⟩

theorem fact4x132096x260778 : directEndpoint [11,7] [2,2,2,2,2,2,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem fact4x918528x1043114 : directEndpoint [11,7,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-680 : ℤ) := by
  refine certified_endpoint [([9,7,1,1],-260),([11,5,1,1],-300),([11,7],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229632x260778,fact4x230400x260778,fact4x132096x260778,by simp⟩

theorem fact4x61440x65194 : directEndpoint [13,1,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-15 : ℤ) := by
  decide +kernel

theorem fact4x36864x65194 : directEndpoint [13,3] [2,2,2,2,2,1,1,1,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem fact4x233472x260778 : directEndpoint [13,3,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-129 : ℤ) := by
  refine certified_endpoint [([11,3,1,1],-84),([13,1,1,1],-15),([13,3],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x58368x65194,fact4x61440x65194,fact4x36864x65194,by simp⟩

theorem fact4x135168x260778 : directEndpoint [13,5] [2,2,2,2,2,2,1,1,1,1,1,1] = (96 : ℤ) := by
  decide +kernel

theorem fact4x921600x1043114 : directEndpoint [13,5,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-525 : ℤ) := by
  refine certified_endpoint [([11,5,1,1],-300),([13,3,1,1],-129),([13,5],96)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x230400x260778,fact4x233472x260778,fact4x135168x260778,by simp⟩

theorem fact4x528384x1043114 : directEndpoint [13,7] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (216 : ℤ) := by
  decide +kernel

theorem fact4x3674112x4172458 : directEndpoint [13,7,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1421 : ℤ) := by
  refine certified_endpoint [([11,7,1,1],-680),([13,5,1,1],-525),([13,7],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x918528x1043114,fact4x921600x1043114,fact4x528384x1043114,by simp⟩

theorem fact4x245760x260778 : directEndpoint [15,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact4x147456x260778 : directEndpoint [15,3] [2,2,2,2,2,2,1,1,1,1,1,1] = (35 : ℤ) := by
  decide +kernel

theorem fact4x933888x1043114 : directEndpoint [15,3,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-184 : ℤ) := by
  refine certified_endpoint [([13,3,1,1],-129),([15,1,1,1],-20),([15,3],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x233472x260778,fact4x245760x260778,fact4x147456x260778,by simp⟩

theorem fact4x540672x1043114 : directEndpoint [15,5] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (131 : ℤ) := by
  decide +kernel

theorem fact4x3686400x4172458 : directEndpoint [15,5,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-840 : ℤ) := by
  refine certified_endpoint [([13,5,1,1],-525),([15,3,1,1],-184),([15,5],131)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x921600x1043114,fact4x933888x1043114,fact4x540672x1043114,by simp⟩

theorem fact4x2113536x4172458 : directEndpoint [15,7] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (347 : ℤ) := by
  refine certified_endpoint [([13,7],216),([15,5],131)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x528384x1043114,fact4x540672x1043114,by simp⟩

theorem fact4x14696448x16689834 : directEndpoint [15,7,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-2608 : ℤ) := by
  refine certified_endpoint [([13,7,1,1],-1421),([15,5,1,1],-840),([15,7],347)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3674112x4172458,fact4x3686400x4172458,fact4x2113536x4172458,by simp⟩

theorem fact4x983040x1043114 : directEndpoint [17,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-25 : ℤ) := by
  decide +kernel

theorem fact4x589824x1043114 : directEndpoint [17,3] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (40 : ℤ) := by
  decide +kernel

theorem fact4x3735552x4172458 : directEndpoint [17,3,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-249 : ℤ) := by
  refine certified_endpoint [([15,3,1,1],-184),([17,1,1,1],-25),([17,3],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x933888x1043114,fact4x983040x1043114,fact4x589824x1043114,by simp⟩

theorem fact4x2162688x4172458 : directEndpoint [17,5] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (171 : ℤ) := by
  decide +kernel

theorem fact4x14745600x16689834 : directEndpoint [17,5,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1260 : ℤ) := by
  refine certified_endpoint [([15,5,1,1],-840),([17,3,1,1],-249),([17,5],171)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3686400x4172458,fact4x3735552x4172458,fact4x2162688x4172458,by simp⟩

theorem fact4x8454144x16689834 : directEndpoint [17,7] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (518 : ℤ) := by
  refine certified_endpoint [([15,7],347),([17,5],171)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2113536x4172458,fact4x2162688x4172458,by simp⟩

theorem fact4x58785792x66759338 : directEndpoint [17,7,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-4386 : ℤ) := by
  refine certified_endpoint [([15,7,1,1],-2608),([17,5,1,1],-1260),([17,7],518)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14696448x16689834,fact4x14745600x16689834,fact4x8454144x16689834,by simp⟩

theorem fact4x57408x60074 : directEndpoint [7,7,1,1] [2,2,2,2,2,2,2,1,1] = (-56 : ℤ) := by
  decide +kernel

theorem fact4x57600x60074 : directEndpoint [9,5,1,1] [2,2,2,2,2,2,2,1,1] = (-70 : ℤ) := by
  decide +kernel

theorem fact4x33024x60074 : directEndpoint [9,7] [2,2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact4x229632x240298 : directEndpoint [9,7,1,1] [2,2,2,2,2,2,2,2,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([7,7,1,1],-56),([9,5,1,1],-70),([9,7],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57408x60074,fact4x57600x60074,fact4x33024x60074,by simp⟩

theorem fact4x58368x60074 : directEndpoint [11,3,1,1] [2,2,2,2,2,2,2,1,1] = (-36 : ℤ) := by
  decide +kernel

theorem fact4x33792x60074 : directEndpoint [11,5] [2,2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact4x230400x240298 : directEndpoint [11,5,1,1] [2,2,2,2,2,2,2,2,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([9,5,1,1],-70),([11,3,1,1],-36),([11,5],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57600x60074,fact4x58368x60074,fact4x33792x60074,by simp⟩

theorem fact4x132096x240298 : directEndpoint [11,7] [2,2,2,2,2,2,2,2,1,1] = (28 : ℤ) := by
  decide +kernel

theorem fact4x918528x961194 : directEndpoint [11,7,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-288 : ℤ) := by
  refine certified_endpoint [([9,7,1,1],-140),([11,5,1,1],-120),([11,7],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229632x240298,fact4x230400x240298,fact4x132096x240298,by simp⟩

theorem fact4x61440x60074 : directEndpoint [13,1,1,1] [2,2,2,2,2,2,2,1,1] = (-7 : ℤ) := by
  decide +kernel

theorem fact4x36864x60074 : directEndpoint [13,3] [2,2,2,2,2,2,2,1,1] = (6 : ℤ) := by
  decide +kernel

theorem fact4x233472x240298 : directEndpoint [13,3,1,1] [2,2,2,2,2,2,2,2,1,1] = (-49 : ℤ) := by
  refine certified_endpoint [([11,3,1,1],-36),([13,1,1,1],-7),([13,3],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x58368x60074,fact4x61440x60074,fact4x36864x60074,by simp⟩

theorem fact4x135168x240298 : directEndpoint [13,5] [2,2,2,2,2,2,2,2,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact4x921600x961194 : directEndpoint [13,5,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-189 : ℤ) := by
  refine certified_endpoint [([11,5,1,1],-120),([13,3,1,1],-49),([13,5],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x230400x240298,fact4x233472x240298,fact4x135168x240298,by simp⟩

theorem fact4x528384x961194 : directEndpoint [13,7] [2,2,2,2,2,2,2,2,2,1,1] = (48 : ℤ) := by
  decide +kernel

theorem fact4x3674112x3844778 : directEndpoint [13,7,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-525 : ℤ) := by
  refine certified_endpoint [([11,7,1,1],-288),([13,5,1,1],-189),([13,7],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x918528x961194,fact4x921600x961194,fact4x528384x961194,by simp⟩

theorem fact4x245760x240298 : directEndpoint [15,1,1,1] [2,2,2,2,2,2,2,2,1,1] = (-8 : ℤ) := by
  decide +kernel

theorem fact4x147456x240298 : directEndpoint [15,3] [2,2,2,2,2,2,2,2,1,1] = (7 : ℤ) := by
  decide +kernel

theorem fact4x933888x961194 : directEndpoint [15,3,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-64 : ℤ) := by
  refine certified_endpoint [([13,3,1,1],-49),([15,1,1,1],-8),([15,3],7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x233472x240298,fact4x245760x240298,fact4x147456x240298,by simp⟩

theorem fact4x540672x961194 : directEndpoint [15,5] [2,2,2,2,2,2,2,2,2,1,1] = (27 : ℤ) := by
  decide +kernel

theorem fact4x3686400x3844778 : directEndpoint [15,5,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([13,5,1,1],-189),([15,3,1,1],-64),([15,5],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x921600x961194,fact4x933888x961194,fact4x540672x961194,by simp⟩

theorem fact4x2113536x3844778 : directEndpoint [15,7] [2,2,2,2,2,2,2,2,2,2,1,1] = (75 : ℤ) := by
  refine certified_endpoint [([13,7],48),([15,5],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x528384x961194,fact4x540672x961194,by simp⟩

theorem fact4x14696448x15379114 : directEndpoint [15,7,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-880 : ℤ) := by
  refine certified_endpoint [([13,7,1,1],-525),([15,5,1,1],-280),([15,7],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3674112x3844778,fact4x3686400x3844778,fact4x2113536x3844778,by simp⟩

theorem fact4x983040x961194 : directEndpoint [17,1,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-9 : ℤ) := by
  decide +kernel

theorem fact4x589824x961194 : directEndpoint [17,3] [2,2,2,2,2,2,2,2,2,1,1] = (8 : ℤ) := by
  decide +kernel

theorem fact4x3735552x3844778 : directEndpoint [17,3,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-81 : ℤ) := by
  refine certified_endpoint [([15,3,1,1],-64),([17,1,1,1],-9),([17,3],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x933888x961194,fact4x983040x961194,fact4x589824x961194,by simp⟩

theorem fact4x2162688x3844778 : directEndpoint [17,5] [2,2,2,2,2,2,2,2,2,2,1,1] = (35 : ℤ) := by
  decide +kernel

theorem fact4x14745600x15379114 : directEndpoint [17,5,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-396 : ℤ) := by
  refine certified_endpoint [([15,5,1,1],-280),([17,3,1,1],-81),([17,5],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3686400x3844778,fact4x3735552x3844778,fact4x2162688x3844778,by simp⟩

theorem fact4x8454144x15379114 : directEndpoint [17,7] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (110 : ℤ) := by
  refine certified_endpoint [([15,7],75),([17,5],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2113536x3844778,fact4x2162688x3844778,by simp⟩

theorem fact4x58785792x61516458 : directEndpoint [17,7,1,1] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (-1386 : ℤ) := by
  refine certified_endpoint [([15,7,1,1],-880),([17,5,1,1],-396),([17,7],110)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14696448x15379114,fact4x14745600x15379114,fact4x8454144x15379114,by simp⟩

theorem fact4x57408x65450 : directEndpoint [7,7,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact4x57600x65450 : directEndpoint [9,5,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact4x33024x65450 : directEndpoint [9,7] [2,2,2,2,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem fact4x229632x261802 : directEndpoint [9,7,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([7,7,1,1],0),([9,5,1,1],-20),([9,7],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57408x65450,fact4x57600x65450,fact4x33024x65450,by simp⟩

theorem fact4x58368x65450 : directEndpoint [11,3,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact4x33792x65450 : directEndpoint [11,5] [2,2,2,2,1,1,1,1,1,1,1,1] = (140 : ℤ) := by
  decide +kernel

theorem fact4x230400x261802 : directEndpoint [11,5,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-160 : ℤ) := by
  refine certified_endpoint [([9,5,1,1],-20),([11,3,1,1],0),([11,5],140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57600x65450,fact4x58368x65450,fact4x33792x65450,by simp⟩

theorem fact4x132096x261802 : directEndpoint [11,7] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (260 : ℤ) := by
  decide +kernel

theorem fact4x918528x1047210 : directEndpoint [11,7,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-560 : ℤ) := by
  refine certified_endpoint [([9,7,1,1],-140),([11,5,1,1],-160),([11,7],260)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229632x261802,fact4x230400x261802,fact4x132096x261802,by simp⟩

theorem fact4x61440x65450 : directEndpoint [13,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (7 : ℤ) := by
  decide +kernel

theorem fact4x36864x65450 : directEndpoint [13,3] [2,2,2,2,1,1,1,1,1,1,1,1] = (56 : ℤ) := by
  decide +kernel

theorem fact4x233472x261802 : directEndpoint [13,3,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-49 : ℤ) := by
  refine certified_endpoint [([11,3,1,1],0),([13,1,1,1],7),([13,3],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x58368x65450,fact4x61440x65450,fact4x36864x65450,by simp⟩

theorem fact4x135168x261802 : directEndpoint [13,5] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (196 : ℤ) := by
  decide +kernel

theorem fact4x921600x1047210 : directEndpoint [13,5,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-405 : ℤ) := by
  refine certified_endpoint [([11,5,1,1],-160),([13,3,1,1],-49),([13,5],196)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x230400x261802,fact4x233472x261802,fact4x135168x261802,by simp⟩

theorem fact4x528384x1047210 : directEndpoint [13,7] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (456 : ℤ) := by
  decide +kernel

theorem fact4x3674112x4188842 : directEndpoint [13,7,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1421 : ℤ) := by
  refine certified_endpoint [([11,7,1,1],-560),([13,5,1,1],-405),([13,7],456)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x918528x1047210,fact4x921600x1047210,fact4x528384x1047210,by simp⟩

theorem fact4x245760x261802 : directEndpoint [15,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact4x147456x261802 : directEndpoint [15,3] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (63 : ℤ) := by
  decide +kernel

theorem fact4x933888x1047210 : directEndpoint [15,3,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  refine certified_endpoint [([13,3,1,1],-49),([15,1,1,1],0),([15,3],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x233472x261802,fact4x245760x261802,fact4x147456x261802,by simp⟩

theorem fact4x540672x1047210 : directEndpoint [15,5] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (259 : ℤ) := by
  decide +kernel

theorem fact4x3686400x4188842 : directEndpoint [15,5,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-776 : ℤ) := by
  refine certified_endpoint [([13,5,1,1],-405),([15,3,1,1],-112),([15,5],259)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x921600x1047210,fact4x933888x1047210,fact4x540672x1047210,by simp⟩

theorem fact4x2113536x4188842 : directEndpoint [15,7] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (715 : ℤ) := by
  refine certified_endpoint [([13,7],456),([15,5],259)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x528384x1047210,fact4x540672x1047210,by simp⟩

theorem fact4x14696448x16755370 : directEndpoint [15,7,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-2912 : ℤ) := by
  refine certified_endpoint [([13,7,1,1],-1421),([15,5,1,1],-776),([15,7],715)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3674112x4188842,fact4x3686400x4188842,fact4x2113536x4188842,by simp⟩

theorem fact4x983040x1047210 : directEndpoint [17,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-7 : ℤ) := by
  decide +kernel

theorem fact4x589824x1047210 : directEndpoint [17,3] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (70 : ℤ) := by
  decide +kernel

theorem fact4x3735552x4188842 : directEndpoint [17,3,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-189 : ℤ) := by
  refine certified_endpoint [([15,3,1,1],-112),([17,1,1,1],-7),([17,3],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x933888x1047210,fact4x983040x1047210,fact4x589824x1047210,by simp⟩

theorem fact4x2162688x4188842 : directEndpoint [17,5] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (329 : ℤ) := by
  decide +kernel

theorem fact4x14745600x16755370 : directEndpoint [17,5,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1294 : ℤ) := by
  refine certified_endpoint [([15,5,1,1],-776),([17,3,1,1],-189),([17,5],329)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3686400x4188842,fact4x3735552x4188842,fact4x2162688x4188842,by simp⟩

theorem fact4x8454144x16755370 : directEndpoint [17,7] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1044 : ℤ) := by
  refine certified_endpoint [([15,7],715),([17,5],329)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2113536x4188842,fact4x2162688x4188842,by simp⟩

theorem fact4x58785792x67021482 : directEndpoint [17,7,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-5250 : ℤ) := by
  refine certified_endpoint [([15,7,1,1],-2912),([17,5,1,1],-1294),([17,7],1044)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14696448x16755370,fact4x14745600x16755370,fact4x8454144x16755370,by simp⟩

theorem fact4x57408x65514 : directEndpoint [7,7,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (328 : ℤ) := by
  decide +kernel

theorem fact4x57600x65514 : directEndpoint [9,5,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (1050 : ℤ) := by
  decide +kernel

theorem fact4x33024x65514 : directEndpoint [9,7] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (270 : ℤ) := by
  decide +kernel

theorem fact4x229632x262058 : directEndpoint [9,7,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1108 : ℤ) := by
  refine certified_endpoint [([7,7,1,1],328),([9,5,1,1],1050),([9,7],270)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57408x65514,fact4x57600x65514,fact4x33024x65514,by simp⟩

theorem fact4x58368x65514 : directEndpoint [11,3,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (540 : ℤ) := by
  decide +kernel

theorem fact4x33792x65514 : directEndpoint [11,5] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (294 : ℤ) := by
  decide +kernel

theorem fact4x230400x262058 : directEndpoint [11,5,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1296 : ℤ) := by
  refine certified_endpoint [([9,5,1,1],1050),([11,3,1,1],540),([11,5],294)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57600x65514,fact4x58368x65514,fact4x33792x65514,by simp⟩

theorem fact4x132096x262058 : directEndpoint [11,7] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (564 : ℤ) := by
  decide +kernel

theorem fact4x918528x1048234 : directEndpoint [11,7,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1840 : ℤ) := by
  refine certified_endpoint [([9,7,1,1],1108),([11,5,1,1],1296),([11,7],564)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229632x262058,fact4x230400x262058,fact4x132096x262058,by simp⟩

theorem fact4x61440x65514 : directEndpoint [13,1,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (57 : ℤ) := by
  decide +kernel

theorem fact4x36864x65514 : directEndpoint [13,3] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (102 : ℤ) := by
  decide +kernel

theorem fact4x233472x262058 : directEndpoint [13,3,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (495 : ℤ) := by
  refine certified_endpoint [([11,3,1,1],540),([13,1,1,1],57),([13,3],102)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x58368x65514,fact4x61440x65514,fact4x36864x65514,by simp⟩

theorem fact4x135168x262058 : directEndpoint [13,5] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (396 : ℤ) := by
  decide +kernel

theorem fact4x921600x1048234 : directEndpoint [13,5,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1395 : ℤ) := by
  refine certified_endpoint [([11,5,1,1],1296),([13,3,1,1],495),([13,5],396)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x230400x262058,fact4x233472x262058,fact4x135168x262058,by simp⟩

theorem fact4x528384x1048234 : directEndpoint [13,7] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (960 : ℤ) := by
  decide +kernel

theorem fact4x3674112x4192938 : directEndpoint [13,7,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2275 : ℤ) := by
  refine certified_endpoint [([11,7,1,1],1840),([13,5,1,1],1395),([13,7],960)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x918528x1048234,fact4x921600x1048234,fact4x528384x1048234,by simp⟩

theorem fact4x245760x262058 : directEndpoint [15,1,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (48 : ℤ) := by
  decide +kernel

theorem fact4x147456x262058 : directEndpoint [15,3] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (111 : ℤ) := by
  decide +kernel

theorem fact4x933888x1048234 : directEndpoint [15,3,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (432 : ℤ) := by
  refine certified_endpoint [([13,3,1,1],495),([15,1,1,1],48),([15,3],111)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x233472x262058,fact4x245760x262058,fact4x147456x262058,by simp⟩

theorem fact4x540672x1048234 : directEndpoint [15,5] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (507 : ℤ) := by
  decide +kernel

theorem fact4x3686400x4192938 : directEndpoint [15,5,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1320 : ℤ) := by
  refine certified_endpoint [([13,5,1,1],1395),([15,3,1,1],432),([15,5],507)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x921600x1048234,fact4x933888x1048234,fact4x540672x1048234,by simp⟩

theorem fact4x2113536x4192938 : directEndpoint [15,7] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1467 : ℤ) := by
  refine certified_endpoint [([13,7],960),([15,5],507)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x528384x1048234,fact4x540672x1048234,by simp⟩

theorem fact4x14696448x16771754 : directEndpoint [15,7,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2128 : ℤ) := by
  refine certified_endpoint [([13,7,1,1],2275),([15,5,1,1],1320),([15,7],1467)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3674112x4192938,fact4x3686400x4192938,fact4x2113536x4192938,by simp⟩

theorem fact4x983040x1048234 : directEndpoint [17,1,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (39 : ℤ) := by
  decide +kernel

theorem fact4x589824x1048234 : directEndpoint [17,3] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem fact4x3735552x4192938 : directEndpoint [17,3,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (351 : ℤ) := by
  refine certified_endpoint [([15,3,1,1],432),([17,1,1,1],39),([17,3],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x933888x1048234,fact4x983040x1048234,fact4x589824x1048234,by simp⟩

theorem fact4x2162688x4192938 : directEndpoint [17,5] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (627 : ℤ) := by
  decide +kernel

theorem fact4x14745600x16771754 : directEndpoint [17,5,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1044 : ℤ) := by
  refine certified_endpoint [([15,5,1,1],1320),([17,3,1,1],351),([17,5],627)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3686400x4192938,fact4x3735552x4192938,fact4x2162688x4192938,by simp⟩

theorem fact4x8454144x16771754 : directEndpoint [17,7] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2094 : ℤ) := by
  refine certified_endpoint [([15,7],1467),([17,5],627)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2113536x4192938,fact4x2162688x4192938,by simp⟩

theorem fact4x58785792x67087018 : directEndpoint [17,7,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1078 : ℤ) := by
  refine certified_endpoint [([15,7,1,1],2128),([17,5,1,1],1044),([17,7],2094)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14696448x16771754,fact4x14745600x16771754,fact4x8454144x16771754,by simp⟩

theorem fact4x57408x43690 : directEndpoint [7,7,1,1] [2,2,2,2,2,2,2,2] = (224 : ℤ) := by
  decide +kernel

theorem fact4x57600x43690 : directEndpoint [9,5,1,1] [2,2,2,2,2,2,2,2] = (140 : ℤ) := by
  decide +kernel

theorem fact4x33024x43690 : directEndpoint [9,7] [2,2,2,2,2,2,2,2] = (-56 : ℤ) := by
  decide +kernel

theorem fact4x229632x174762 : directEndpoint [9,7,1,1] [2,2,2,2,2,2,2,2,2] = (420 : ℤ) := by
  refine certified_endpoint [([7,7,1,1],224),([9,5,1,1],140),([9,7],-56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57408x43690,fact4x57600x43690,fact4x33024x43690,by simp⟩

theorem fact4x58368x43690 : directEndpoint [11,3,1,1] [2,2,2,2,2,2,2,2] = (48 : ℤ) := by
  decide +kernel

theorem fact4x33792x43690 : directEndpoint [11,5] [2,2,2,2,2,2,2,2] = (-28 : ℤ) := by
  decide +kernel

theorem fact4x230400x174762 : directEndpoint [11,5,1,1] [2,2,2,2,2,2,2,2,2] = (216 : ℤ) := by
  refine certified_endpoint [([9,5,1,1],140),([11,3,1,1],48),([11,5],-28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57600x43690,fact4x58368x43690,fact4x33792x43690,by simp⟩

theorem fact4x132096x174762 : directEndpoint [11,7] [2,2,2,2,2,2,2,2,2] = (-84 : ℤ) := by
  decide +kernel

theorem fact4x918528x699050 : directEndpoint [11,7,1,1] [2,2,2,2,2,2,2,2,2,2] = (720 : ℤ) := by
  refine certified_endpoint [([9,7,1,1],420),([11,5,1,1],216),([11,7],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229632x174762,fact4x230400x174762,fact4x132096x174762,by simp⟩

theorem fact4x61440x43690 : directEndpoint [13,1,1,1] [2,2,2,2,2,2,2,2] = (7 : ℤ) := by
  decide +kernel

theorem fact4x36864x43690 : directEndpoint [13,3] [2,2,2,2,2,2,2,2] = (-8 : ℤ) := by
  decide +kernel

theorem fact4x233472x174762 : directEndpoint [13,3,1,1] [2,2,2,2,2,2,2,2,2] = (63 : ℤ) := by
  refine certified_endpoint [([11,3,1,1],48),([13,1,1,1],7),([13,3],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x58368x43690,fact4x61440x43690,fact4x36864x43690,by simp⟩

theorem fact4x135168x174762 : directEndpoint [13,5] [2,2,2,2,2,2,2,2,2] = (-36 : ℤ) := by
  decide +kernel

theorem fact4x921600x699050 : directEndpoint [13,5,1,1] [2,2,2,2,2,2,2,2,2,2] = (315 : ℤ) := by
  refine certified_endpoint [([11,5,1,1],216),([13,3,1,1],63),([13,5],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x230400x174762,fact4x233472x174762,fact4x135168x174762,by simp⟩

theorem fact4x528384x699050 : directEndpoint [13,7] [2,2,2,2,2,2,2,2,2,2] = (-120 : ℤ) := by
  decide +kernel

theorem fact4x3674112x2796202 : directEndpoint [13,7,1,1] [2,2,2,2,2,2,2,2,2,2,2] = (1155 : ℤ) := by
  refine certified_endpoint [([11,7,1,1],720),([13,5,1,1],315),([13,7],-120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x918528x699050,fact4x921600x699050,fact4x528384x699050,by simp⟩

theorem fact4x245760x174762 : directEndpoint [15,1,1,1] [2,2,2,2,2,2,2,2,2] = (8 : ℤ) := by
  decide +kernel

theorem fact4x147456x174762 : directEndpoint [15,3] [2,2,2,2,2,2,2,2,2] = (-9 : ℤ) := by
  decide +kernel

theorem fact4x933888x699050 : directEndpoint [15,3,1,1] [2,2,2,2,2,2,2,2,2,2] = (80 : ℤ) := by
  refine certified_endpoint [([13,3,1,1],63),([15,1,1,1],8),([15,3],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x233472x174762,fact4x245760x174762,fact4x147456x174762,by simp⟩

theorem fact4x540672x699050 : directEndpoint [15,5] [2,2,2,2,2,2,2,2,2,2] = (-45 : ℤ) := by
  decide +kernel

theorem fact4x3686400x2796202 : directEndpoint [15,5,1,1] [2,2,2,2,2,2,2,2,2,2,2] = (440 : ℤ) := by
  refine certified_endpoint [([13,5,1,1],315),([15,3,1,1],80),([15,5],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x921600x699050,fact4x933888x699050,fact4x540672x699050,by simp⟩

theorem fact4x2113536x2796202 : directEndpoint [15,7] [2,2,2,2,2,2,2,2,2,2,2] = (-165 : ℤ) := by
  refine certified_endpoint [([13,7],-120),([15,5],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x528384x699050,fact4x540672x699050,by simp⟩

theorem fact4x14696448x11184810 : directEndpoint [15,7,1,1] [2,2,2,2,2,2,2,2,2,2,2,2] = (1760 : ℤ) := by
  refine certified_endpoint [([13,7,1,1],1155),([15,5,1,1],440),([15,7],-165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3674112x2796202,fact4x3686400x2796202,fact4x2113536x2796202,by simp⟩

theorem fact4x983040x699050 : directEndpoint [17,1,1,1] [2,2,2,2,2,2,2,2,2,2] = (9 : ℤ) := by
  decide +kernel

theorem fact4x589824x699050 : directEndpoint [17,3] [2,2,2,2,2,2,2,2,2,2] = (-10 : ℤ) := by
  decide +kernel

theorem fact4x3735552x2796202 : directEndpoint [17,3,1,1] [2,2,2,2,2,2,2,2,2,2,2] = (99 : ℤ) := by
  refine certified_endpoint [([15,3,1,1],80),([17,1,1,1],9),([17,3],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x933888x699050,fact4x983040x699050,fact4x589824x699050,by simp⟩

theorem fact4x2162688x2796202 : directEndpoint [17,5] [2,2,2,2,2,2,2,2,2,2,2] = (-55 : ℤ) := by
  decide +kernel

theorem fact4x14745600x11184810 : directEndpoint [17,5,1,1] [2,2,2,2,2,2,2,2,2,2,2,2] = (594 : ℤ) := by
  refine certified_endpoint [([15,5,1,1],440),([17,3,1,1],99),([17,5],-55)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3686400x2796202,fact4x3735552x2796202,fact4x2162688x2796202,by simp⟩

theorem fact4x8454144x11184810 : directEndpoint [17,7] [2,2,2,2,2,2,2,2,2,2,2,2] = (-220 : ℤ) := by
  refine certified_endpoint [([15,7],-165),([17,5],-55)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2113536x2796202,fact4x2162688x2796202,by simp⟩

theorem fact4x58785792x44739242 : directEndpoint [17,7,1,1] [2,2,2,2,2,2,2,2,2,2,2,2,2] = (2574 : ℤ) := by
  refine certified_endpoint [([15,7,1,1],1760),([17,5,1,1],594),([17,7],-220)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14696448x11184810,fact4x14745600x11184810,fact4x8454144x11184810,by simp⟩

theorem fact4x57472x64170 : directEndpoint [8,6,1,1] [2,2,2,2,2,2,1,1,1,1] = (-90 : ℤ) := by
  decide +kernel

theorem fact4x32896x64170 : directEndpoint [8,8] [2,2,2,2,2,2,1,1,1,1] = (10 : ℤ) := by
  decide +kernel

theorem fact4x229504x256682 : directEndpoint [8,8,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([7,7,1,1],-16),([8,6,1,1],-90),([8,8],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57408x64170,fact4x57472x64170,fact4x32896x64170,by simp⟩

theorem fact4x57856x64170 : directEndpoint [10,4,1,1] [2,2,2,2,2,2,1,1,1,1] = (-88 : ℤ) := by
  decide +kernel

theorem fact4x33280x64170 : directEndpoint [10,6] [2,2,2,2,2,2,1,1,1,1] = (32 : ℤ) := by
  decide +kernel

theorem fact4x229888x256682 : directEndpoint [10,6,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([8,6,1,1],-90),([10,4,1,1],-88),([10,6],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57472x64170,fact4x57856x64170,fact4x33280x64170,by simp⟩

theorem fact4x131584x256682 : directEndpoint [10,8] [2,2,2,2,2,2,2,1,1,1,1] = (42 : ℤ) := by
  decide +kernel

theorem fact4x918016x1026730 : directEndpoint [10,8,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-336 : ℤ) := by
  refine certified_endpoint [([8,8,1,1],-84),([10,6,1,1],-210),([10,8],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229504x256682,fact4x229888x256682,fact4x131584x256682,by simp⟩

theorem fact4x59392x64170 : directEndpoint [12,2,1,1] [2,2,2,2,2,2,1,1,1,1] = (-28 : ℤ) := by
  decide +kernel

theorem fact4x34816x64170 : directEndpoint [12,4] [2,2,2,2,2,2,1,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem fact4x231424x256682 : directEndpoint [12,4,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([10,4,1,1],-88),([12,2,1,1],-28),([12,4],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57856x64170,fact4x59392x64170,fact4x34816x64170,by simp⟩

theorem fact4x133120x256682 : directEndpoint [12,6] [2,2,2,2,2,2,2,1,1,1,1] = (56 : ℤ) := by
  decide +kernel

theorem fact4x919552x1026730 : directEndpoint [12,6,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-406 : ℤ) := by
  refine certified_endpoint [([10,6,1,1],-210),([12,4,1,1],-140),([12,6],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229888x256682,fact4x231424x256682,fact4x133120x256682,by simp⟩

theorem fact4x526336x1026730 : directEndpoint [12,8] [2,2,2,2,2,2,2,2,1,1,1,1] = (98 : ℤ) := by
  decide +kernel

theorem fact4x3672064x4106922 : directEndpoint [12,8,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-840 : ℤ) := by
  refine certified_endpoint [([10,8,1,1],-336),([12,6,1,1],-406),([12,8],98)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x918016x1026730,fact4x919552x1026730,fact4x526336x1026730,by simp⟩

theorem fact4x237568x256682 : directEndpoint [14,2,1,1] [2,2,2,2,2,2,2,1,1,1,1] = (-36 : ℤ) := by
  decide +kernel

theorem fact4x139264x256682 : directEndpoint [14,4] [2,2,2,2,2,2,2,1,1,1,1] = (32 : ℤ) := by
  decide +kernel

theorem fact4x925696x1026730 : directEndpoint [14,4,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-208 : ℤ) := by
  refine certified_endpoint [([12,4,1,1],-140),([14,2,1,1],-36),([14,4],32)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x231424x256682,fact4x237568x256682,fact4x139264x256682,by simp⟩

theorem fact4x532480x1026730 : directEndpoint [14,6] [2,2,2,2,2,2,2,2,1,1,1,1] = (88 : ℤ) := by
  decide +kernel

theorem fact4x3678208x4106922 : directEndpoint [14,6,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-702 : ℤ) := by
  refine certified_endpoint [([12,6,1,1],-406),([14,4,1,1],-208),([14,6],88)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x919552x1026730,fact4x925696x1026730,fact4x532480x1026730,by simp⟩

theorem fact4x2105344x4106922 : directEndpoint [14,8] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (186 : ℤ) := by
  refine certified_endpoint [([12,8],98),([14,6],88)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x526336x1026730,fact4x532480x1026730,by simp⟩

theorem fact4x14688256x16427690 : directEndpoint [14,8,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-1728 : ℤ) := by
  refine certified_endpoint [([12,8,1,1],-840),([14,6,1,1],-702),([14,8],186)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3672064x4106922,fact4x3678208x4106922,fact4x2105344x4106922,by simp⟩

theorem fact4x950272x1026730 : directEndpoint [16,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem fact4x557056x1026730 : directEndpoint [16,4] [2,2,2,2,2,2,2,2,1,1,1,1] = (41 : ℤ) := by
  decide +kernel

theorem fact4x3702784x4106922 : directEndpoint [16,4,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-294 : ℤ) := by
  refine certified_endpoint [([14,4,1,1],-208),([16,2,1,1],-45),([16,4],41)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x925696x1026730,fact4x950272x1026730,fact4x557056x1026730,by simp⟩

theorem fact4x2129920x4106922 : directEndpoint [16,6] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (129 : ℤ) := by
  decide +kernel

theorem fact4x14712832x16427690 : directEndpoint [16,6,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-1125 : ℤ) := by
  refine certified_endpoint [([14,6,1,1],-702),([16,4,1,1],-294),([16,6],129)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3678208x4106922,fact4x3702784x4106922,fact4x2129920x4106922,by simp⟩

theorem fact4x8421376x16427690 : directEndpoint [16,8] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (315 : ℤ) := by
  refine certified_endpoint [([14,8],186),([16,6],129)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2105344x4106922,fact4x2129920x4106922,by simp⟩

theorem fact4x58753024x65710762 : directEndpoint [16,8,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-3168 : ℤ) := by
  refine certified_endpoint [([14,8,1,1],-1728),([16,6,1,1],-1125),([16,8],315)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14688256x16427690,fact4x14712832x16427690,fact4x8421376x16427690,by simp⟩

theorem fact4x57472x65194 : directEndpoint [8,6,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-120 : ℤ) := by
  decide +kernel

theorem fact4x32896x65194 : directEndpoint [8,8] [2,2,2,2,2,1,1,1,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact4x229504x260778 : directEndpoint [8,8,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([7,7,1,1],-56),([8,6,1,1],-120),([8,8],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57408x65194,fact4x57472x65194,fact4x32896x65194,by simp⟩

theorem fact4x57856x65194 : directEndpoint [10,4,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-140 : ℤ) := by
  decide +kernel

theorem fact4x33280x65194 : directEndpoint [10,6] [2,2,2,2,2,1,1,1,1,1,1] = (70 : ℤ) := by
  decide +kernel

theorem fact4x229888x260778 : directEndpoint [10,6,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-330 : ℤ) := by
  refine certified_endpoint [([8,6,1,1],-120),([10,4,1,1],-140),([10,6],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57472x65194,fact4x57856x65194,fact4x33280x65194,by simp⟩

theorem fact4x131584x260778 : directEndpoint [10,8] [2,2,2,2,2,2,1,1,1,1,1,1] = (90 : ℤ) := by
  decide +kernel

theorem fact4x918016x1043114 : directEndpoint [10,8,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-504 : ℤ) := by
  refine certified_endpoint [([8,8,1,1],-84),([10,6,1,1],-330),([10,8],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229504x260778,fact4x229888x260778,fact4x131584x260778,by simp⟩

theorem fact4x59392x65194 : directEndpoint [12,2,1,1] [2,2,2,2,2,1,1,1,1,1,1] = (-46 : ℤ) := by
  decide +kernel

theorem fact4x34816x65194 : directEndpoint [12,4] [2,2,2,2,2,1,1,1,1,1,1] = (50 : ℤ) := by
  decide +kernel

theorem fact4x231424x260778 : directEndpoint [12,4,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-236 : ℤ) := by
  refine certified_endpoint [([10,4,1,1],-140),([12,2,1,1],-46),([12,4],50)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57856x65194,fact4x59392x65194,fact4x34816x65194,by simp⟩

theorem fact4x133120x260778 : directEndpoint [12,6] [2,2,2,2,2,2,1,1,1,1,1,1] = (120 : ℤ) := by
  decide +kernel

theorem fact4x919552x1043114 : directEndpoint [12,6,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-686 : ℤ) := by
  refine certified_endpoint [([10,6,1,1],-330),([12,4,1,1],-236),([12,6],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229888x260778,fact4x231424x260778,fact4x133120x260778,by simp⟩

theorem fact4x526336x1043114 : directEndpoint [12,8] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (210 : ℤ) := by
  decide +kernel

theorem fact4x3672064x4172458 : directEndpoint [12,8,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1400 : ℤ) := by
  refine certified_endpoint [([10,8,1,1],-504),([12,6,1,1],-686),([12,8],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x918016x1043114,fact4x919552x1043114,fact4x526336x1043114,by simp⟩

theorem fact4x237568x260778 : directEndpoint [14,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-60 : ℤ) := by
  decide +kernel

theorem fact4x139264x260778 : directEndpoint [14,4] [2,2,2,2,2,2,1,1,1,1,1,1] = (64 : ℤ) := by
  decide +kernel

theorem fact4x925696x1043114 : directEndpoint [14,4,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-360 : ℤ) := by
  refine certified_endpoint [([12,4,1,1],-236),([14,2,1,1],-60),([14,4],64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x231424x260778,fact4x237568x260778,fact4x139264x260778,by simp⟩

theorem fact4x532480x1043114 : directEndpoint [14,6] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (184 : ℤ) := by
  decide +kernel

theorem fact4x3678208x4172458 : directEndpoint [14,6,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1230 : ℤ) := by
  refine certified_endpoint [([12,6,1,1],-686),([14,4,1,1],-360),([14,6],184)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x919552x1043114,fact4x925696x1043114,fact4x532480x1043114,by simp⟩

theorem fact4x2105344x4172458 : directEndpoint [14,8] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (394 : ℤ) := by
  refine certified_endpoint [([12,8],210),([14,6],184)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x526336x1043114,fact4x532480x1043114,by simp⟩

theorem fact4x14688256x16689834 : directEndpoint [14,8,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-3024 : ℤ) := by
  refine certified_endpoint [([12,8,1,1],-1400),([14,6,1,1],-1230),([14,8],394)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3672064x4172458,fact4x3678208x4172458,fact4x2105344x4172458,by simp⟩

theorem fact4x950272x1043114 : directEndpoint [16,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-75 : ℤ) := by
  decide +kernel

theorem fact4x557056x1043114 : directEndpoint [16,4] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (79 : ℤ) := by
  decide +kernel

theorem fact4x3702784x4172458 : directEndpoint [16,4,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-514 : ℤ) := by
  refine certified_endpoint [([14,4,1,1],-360),([16,2,1,1],-75),([16,4],79)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x925696x1043114,fact4x950272x1043114,fact4x557056x1043114,by simp⟩

theorem fact4x2129920x4172458 : directEndpoint [16,6] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (263 : ℤ) := by
  decide +kernel

theorem fact4x14712832x16689834 : directEndpoint [16,6,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-2007 : ℤ) := by
  refine certified_endpoint [([14,6,1,1],-1230),([16,4,1,1],-514),([16,6],263)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3678208x4172458,fact4x3702784x4172458,fact4x2129920x4172458,by simp⟩

theorem fact4x8421376x16689834 : directEndpoint [16,8] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (657 : ℤ) := by
  refine certified_endpoint [([14,8],394),([16,6],263)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2105344x4172458,fact4x2129920x4172458,by simp⟩

theorem fact4x58753024x66759338 : directEndpoint [16,8,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-5688 : ℤ) := by
  refine certified_endpoint [([14,8,1,1],-3024),([16,6,1,1],-2007),([16,8],657)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14688256x16689834,fact4x14712832x16689834,fact4x8421376x16689834,by simp⟩

theorem fact4x57472x60074 : directEndpoint [8,6,1,1] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact4x32896x60074 : directEndpoint [8,8] [2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact4x229504x240298 : directEndpoint [8,8,1,1] [2,2,2,2,2,2,2,2,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([7,7,1,1],-56),([8,6,1,1],0),([8,8],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57408x60074,fact4x57472x60074,fact4x32896x60074,by simp⟩

theorem fact4x57856x60074 : directEndpoint [10,4,1,1] [2,2,2,2,2,2,2,1,1] = (-28 : ℤ) := by
  decide +kernel

theorem fact4x33280x60074 : directEndpoint [10,6] [2,2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact4x229888x240298 : directEndpoint [10,6,1,1] [2,2,2,2,2,2,2,2,1,1] = (-42 : ℤ) := by
  refine certified_endpoint [([8,6,1,1],0),([10,4,1,1],-28),([10,6],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57472x60074,fact4x57856x60074,fact4x33280x60074,by simp⟩

theorem fact4x131584x240298 : directEndpoint [10,8] [2,2,2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact4x918016x961194 : directEndpoint [10,8,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([8,8,1,1],56),([10,6,1,1],-42),([10,8],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229504x240298,fact4x229888x240298,fact4x131584x240298,by simp⟩

theorem fact4x59392x60074 : directEndpoint [12,2,1,1] [2,2,2,2,2,2,2,1,1] = (-14 : ℤ) := by
  decide +kernel

theorem fact4x34816x60074 : directEndpoint [12,4] [2,2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact4x231424x240298 : directEndpoint [12,4,1,1] [2,2,2,2,2,2,2,2,1,1] = (-56 : ℤ) := by
  refine certified_endpoint [([10,4,1,1],-28),([12,2,1,1],-14),([12,4],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57856x60074,fact4x59392x60074,fact4x34816x60074,by simp⟩

theorem fact4x133120x240298 : directEndpoint [12,6] [2,2,2,2,2,2,2,2,1,1] = (28 : ℤ) := by
  decide +kernel

theorem fact4x919552x961194 : directEndpoint [12,6,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-126 : ℤ) := by
  refine certified_endpoint [([10,6,1,1],-42),([12,4,1,1],-56),([12,6],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229888x240298,fact4x231424x240298,fact4x133120x240298,by simp⟩

theorem fact4x526336x961194 : directEndpoint [12,8] [2,2,2,2,2,2,2,2,2,1,1] = (42 : ℤ) := by
  decide +kernel

theorem fact4x3672064x3844778 : directEndpoint [12,8,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-168 : ℤ) := by
  refine certified_endpoint [([10,8,1,1],0),([12,6,1,1],-126),([12,8],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x918016x961194,fact4x919552x961194,fact4x526336x961194,by simp⟩

theorem fact4x237568x240298 : directEndpoint [14,2,1,1] [2,2,2,2,2,2,2,2,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact4x139264x240298 : directEndpoint [14,4] [2,2,2,2,2,2,2,2,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact4x925696x961194 : directEndpoint [14,4,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-96 : ℤ) := by
  refine certified_endpoint [([12,4,1,1],-56),([14,2,1,1],-20),([14,4],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x231424x240298,fact4x237568x240298,fact4x139264x240298,by simp⟩

theorem fact4x532480x961194 : directEndpoint [14,6] [2,2,2,2,2,2,2,2,2,1,1] = (48 : ℤ) := by
  decide +kernel

theorem fact4x3678208x3844778 : directEndpoint [14,6,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-270 : ℤ) := by
  refine certified_endpoint [([12,6,1,1],-126),([14,4,1,1],-96),([14,6],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x919552x961194,fact4x925696x961194,fact4x532480x961194,by simp⟩

theorem fact4x2105344x3844778 : directEndpoint [14,8] [2,2,2,2,2,2,2,2,2,2,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([12,8],42),([14,6],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x526336x961194,fact4x532480x961194,by simp⟩

theorem fact4x14688256x15379114 : directEndpoint [14,8,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-528 : ℤ) := by
  refine certified_endpoint [([12,8,1,1],-168),([14,6,1,1],-270),([14,8],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3672064x3844778,fact4x3678208x3844778,fact4x2105344x3844778,by simp⟩

theorem fact4x950272x961194 : directEndpoint [16,2,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-27 : ℤ) := by
  decide +kernel

theorem fact4x557056x961194 : directEndpoint [16,4] [2,2,2,2,2,2,2,2,2,1,1] = (27 : ℤ) := by
  decide +kernel

theorem fact4x3702784x3844778 : directEndpoint [16,4,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-150 : ℤ) := by
  refine certified_endpoint [([14,4,1,1],-96),([16,2,1,1],-27),([16,4],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x925696x961194,fact4x950272x961194,fact4x557056x961194,by simp⟩

theorem fact4x2129920x3844778 : directEndpoint [16,6] [2,2,2,2,2,2,2,2,2,2,1,1] = (75 : ℤ) := by
  decide +kernel

theorem fact4x14712832x15379114 : directEndpoint [16,6,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-495 : ℤ) := by
  refine certified_endpoint [([14,6,1,1],-270),([16,4,1,1],-150),([16,6],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3678208x3844778,fact4x3702784x3844778,fact4x2129920x3844778,by simp⟩

theorem fact4x8421376x15379114 : directEndpoint [16,8] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (165 : ℤ) := by
  refine certified_endpoint [([14,8],90),([16,6],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2105344x3844778,fact4x2129920x3844778,by simp⟩

theorem fact4x58753024x61516458 : directEndpoint [16,8,1,1] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (-1188 : ℤ) := by
  refine certified_endpoint [([14,8,1,1],-528),([16,6,1,1],-495),([16,8],165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14688256x15379114,fact4x14712832x15379114,fact4x8421376x15379114,by simp⟩

theorem fact4x57472x65450 : directEndpoint [8,6,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-18 : ℤ) := by
  decide +kernel

theorem fact4x32896x65450 : directEndpoint [8,8] [2,2,2,2,1,1,1,1,1,1,1,1] = (46 : ℤ) := by
  decide +kernel

theorem fact4x229504x261802 : directEndpoint [8,8,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-64 : ℤ) := by
  refine certified_endpoint [([7,7,1,1],0),([8,6,1,1],-18),([8,8],46)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57408x65450,fact4x57472x65450,fact4x32896x65450,by simp⟩

theorem fact4x57856x65450 : directEndpoint [10,4,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact4x33280x65450 : directEndpoint [10,6] [2,2,2,2,1,1,1,1,1,1,1,1] = (152 : ℤ) := by
  decide +kernel

theorem fact4x229888x261802 : directEndpoint [10,6,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-170 : ℤ) := by
  refine certified_endpoint [([8,6,1,1],-18),([10,4,1,1],0),([10,6],152)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57472x65450,fact4x57856x65450,fact4x33280x65450,by simp⟩

theorem fact4x131584x261802 : directEndpoint [10,8] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (198 : ℤ) := by
  decide +kernel

theorem fact4x918016x1047210 : directEndpoint [10,8,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-432 : ℤ) := by
  refine certified_endpoint [([8,8,1,1],-64),([10,6,1,1],-170),([10,8],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229504x261802,fact4x229888x261802,fact4x131584x261802,by simp⟩

theorem fact4x59392x65450 : directEndpoint [12,2,1,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (4 : ℤ) := by
  decide +kernel

theorem fact4x34816x65450 : directEndpoint [12,4] [2,2,2,2,1,1,1,1,1,1,1,1] = (100 : ℤ) := by
  decide +kernel

theorem fact4x231424x261802 : directEndpoint [12,4,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-96 : ℤ) := by
  refine certified_endpoint [([10,4,1,1],0),([12,2,1,1],4),([12,4],100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57856x65450,fact4x59392x65450,fact4x34816x65450,by simp⟩

theorem fact4x133120x261802 : directEndpoint [12,6] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  decide +kernel

theorem fact4x919552x1047210 : directEndpoint [12,6,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-518 : ℤ) := by
  refine certified_endpoint [([10,6,1,1],-170),([12,4,1,1],-96),([12,6],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229888x261802,fact4x231424x261802,fact4x133120x261802,by simp⟩

theorem fact4x526336x1047210 : directEndpoint [12,8] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (450 : ℤ) := by
  decide +kernel

theorem fact4x3672064x4188842 : directEndpoint [12,8,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1400 : ℤ) := by
  refine certified_endpoint [([10,8,1,1],-432),([12,6,1,1],-518),([12,8],450)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x918016x1047210,fact4x919552x1047210,fact4x526336x1047210,by simp⟩

theorem fact4x237568x261802 : directEndpoint [14,2,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact4x139264x261802 : directEndpoint [14,4] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (124 : ℤ) := by
  decide +kernel

theorem fact4x925696x1047210 : directEndpoint [14,4,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([12,4,1,1],-96),([14,2,1,1],-20),([14,4],124)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x231424x261802,fact4x237568x261802,fact4x139264x261802,by simp⟩

theorem fact4x532480x1047210 : directEndpoint [14,6] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (376 : ℤ) := by
  decide +kernel

theorem fact4x3678208x4188842 : directEndpoint [14,6,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1134 : ℤ) := by
  refine certified_endpoint [([12,6,1,1],-518),([14,4,1,1],-240),([14,6],376)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x919552x1047210,fact4x925696x1047210,fact4x532480x1047210,by simp⟩

theorem fact4x2105344x4188842 : directEndpoint [14,8] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (826 : ℤ) := by
  refine certified_endpoint [([12,8],450),([14,6],376)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x526336x1047210,fact4x532480x1047210,by simp⟩

theorem fact4x14688256x16755370 : directEndpoint [14,8,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-3360 : ℤ) := by
  refine certified_endpoint [([12,8,1,1],-1400),([14,6,1,1],-1134),([14,8],826)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3672064x4188842,fact4x3678208x4188842,fact4x2105344x4188842,by simp⟩

theorem fact4x950272x1047210 : directEndpoint [16,2,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem fact4x557056x1047210 : directEndpoint [16,4] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (149 : ℤ) := by
  decide +kernel

theorem fact4x3702784x4188842 : directEndpoint [16,4,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-434 : ℤ) := by
  refine certified_endpoint [([14,4,1,1],-240),([16,2,1,1],-45),([16,4],149)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x925696x1047210,fact4x950272x1047210,fact4x557056x1047210,by simp⟩

theorem fact4x2129920x4188842 : directEndpoint [16,6] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (525 : ℤ) := by
  decide +kernel

theorem fact4x14712832x16755370 : directEndpoint [16,6,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-2093 : ℤ) := by
  refine certified_endpoint [([14,6,1,1],-1134),([16,4,1,1],-434),([16,6],525)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3678208x4188842,fact4x3702784x4188842,fact4x2129920x4188842,by simp⟩

theorem fact4x8421376x16755370 : directEndpoint [16,8] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1351 : ℤ) := by
  refine certified_endpoint [([14,8],826),([16,6],525)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2105344x4188842,fact4x2129920x4188842,by simp⟩

theorem fact4x58753024x67021482 : directEndpoint [16,8,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-6804 : ℤ) := by
  refine certified_endpoint [([14,8,1,1],-3360),([16,6,1,1],-2093),([16,8],1351)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14688256x16755370,fact4x14712832x16755370,fact4x8421376x16755370,by simp⟩

theorem fact4x131328x256682 : directEndpoint [9,9] [2,2,2,2,2,2,2,1,1,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact4x917760x1026730 : directEndpoint [9,9,1,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-70 : ℤ) := by
  refine certified_endpoint [([8,8,1,1],-84),([9,7,1,1],-140),([9,9],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229504x256682,fact4x229632x256682,fact4x131328x256682,by simp⟩

theorem fact4x525312x1026730 : directEndpoint [11,9] [2,2,2,2,2,2,2,2,1,1,1,1] = (70 : ℤ) := by
  decide +kernel

theorem fact4x3671040x4106922 : directEndpoint [11,9,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-540 : ℤ) := by
  refine certified_endpoint [([9,9,1,1],-70),([11,7,1,1],-400),([11,9],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x917760x1026730,fact4x918528x1026730,fact4x525312x1026730,by simp⟩

theorem fact4x2101248x4106922 : directEndpoint [13,9] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (174 : ℤ) := by
  refine certified_endpoint [([11,9],70),([13,7],104)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x525312x1026730,fact4x528384x1026730,by simp⟩

theorem fact4x14684160x16427690 : directEndpoint [13,9,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-1575 : ℤ) := by
  refine certified_endpoint [([11,9,1,1],-540),([13,7,1,1],-861),([13,9],174)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3671040x4106922,fact4x3674112x4106922,fact4x2101248x4106922,by simp⟩

theorem fact4x8404992x16427690 : directEndpoint [15,9] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (345 : ℤ) := by
  refine certified_endpoint [([13,9],174),([15,7],171)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2101248x4106922,fact4x2113536x4106922,by simp⟩

theorem fact4x58736640x65710762 : directEndpoint [15,9,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-3520 : ℤ) := by
  refine certified_endpoint [([13,9,1,1],-1575),([15,7,1,1],-1600),([15,9],345)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14684160x16427690,fact4x14696448x16427690,fact4x8404992x16427690,by simp⟩

theorem fact4x131328x260778 : directEndpoint [9,9] [2,2,2,2,2,2,1,1,1,1,1,1] = (34 : ℤ) := by
  decide +kernel

theorem fact4x917760x1043114 : directEndpoint [9,9,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([8,8,1,1],-84),([9,7,1,1],-260),([9,9],34)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229504x260778,fact4x229632x260778,fact4x131328x260778,by simp⟩

theorem fact4x525312x1043114 : directEndpoint [11,9] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (154 : ℤ) := by
  decide +kernel

theorem fact4x3671040x4172458 : directEndpoint [11,9,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1044 : ℤ) := by
  refine certified_endpoint [([9,9,1,1],-210),([11,7,1,1],-680),([11,9],154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x917760x1043114,fact4x918528x1043114,fact4x525312x1043114,by simp⟩

theorem fact4x2101248x4172458 : directEndpoint [13,9] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (370 : ℤ) := by
  refine certified_endpoint [([11,9],154),([13,7],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x525312x1043114,fact4x528384x1043114,by simp⟩

theorem fact4x14684160x16689834 : directEndpoint [13,9,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-2835 : ℤ) := by
  refine certified_endpoint [([11,9,1,1],-1044),([13,7,1,1],-1421),([13,9],370)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3671040x4172458,fact4x3674112x4172458,fact4x2101248x4172458,by simp⟩

theorem fact4x8404992x16689834 : directEndpoint [15,9] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (717 : ℤ) := by
  refine certified_endpoint [([13,9],370),([15,7],347)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2101248x4172458,fact4x2113536x4172458,by simp⟩

theorem fact4x58736640x66759338 : directEndpoint [15,9,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-6160 : ℤ) := by
  refine certified_endpoint [([13,9,1,1],-2835),([15,7,1,1],-2608),([15,9],717)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14684160x16689834,fact4x14696448x16689834,fact4x8404992x16689834,by simp⟩

theorem fact4x131328x240298 : directEndpoint [9,9] [2,2,2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact4x917760x961194 : directEndpoint [9,9,1,1] [2,2,2,2,2,2,2,2,2,1,1] = (-210 : ℤ) := by
  refine certified_endpoint [([8,8,1,1],56),([9,7,1,1],-140),([9,9],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229504x240298,fact4x229632x240298,fact4x131328x240298,by simp⟩

theorem fact4x525312x961194 : directEndpoint [11,9] [2,2,2,2,2,2,2,2,2,1,1] = (42 : ℤ) := by
  decide +kernel

theorem fact4x3671040x3844778 : directEndpoint [11,9,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-540 : ℤ) := by
  refine certified_endpoint [([9,9,1,1],-210),([11,7,1,1],-288),([11,9],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x917760x961194,fact4x918528x961194,fact4x525312x961194,by simp⟩

theorem fact4x2101248x3844778 : directEndpoint [13,9] [2,2,2,2,2,2,2,2,2,2,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([11,9],42),([13,7],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x525312x961194,fact4x528384x961194,by simp⟩

theorem fact4x14684160x15379114 : directEndpoint [13,9,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-1155 : ℤ) := by
  refine certified_endpoint [([11,9,1,1],-540),([13,7,1,1],-525),([13,9],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3671040x3844778,fact4x3674112x3844778,fact4x2101248x3844778,by simp⟩

theorem fact4x8404992x15379114 : directEndpoint [15,9] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (165 : ℤ) := by
  refine certified_endpoint [([13,9],90),([15,7],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2101248x3844778,fact4x2113536x3844778,by simp⟩

theorem fact4x58736640x61516458 : directEndpoint [15,9,1,1] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (-2200 : ℤ) := by
  refine certified_endpoint [([13,9,1,1],-1155),([15,7,1,1],-880),([15,9],165)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14684160x15379114,fact4x14696448x15379114,fact4x8404992x15379114,by simp⟩

theorem fact4x131328x261802 : directEndpoint [9,9] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (74 : ℤ) := by
  decide +kernel

theorem fact4x917760x1047210 : directEndpoint [9,9,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-150 : ℤ) := by
  refine certified_endpoint [([8,8,1,1],-64),([9,7,1,1],-140),([9,9],74)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229504x261802,fact4x229632x261802,fact4x131328x261802,by simp⟩

theorem fact4x525312x1047210 : directEndpoint [11,9] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (334 : ℤ) := by
  decide +kernel

theorem fact4x3671040x4188842 : directEndpoint [11,9,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1044 : ℤ) := by
  refine certified_endpoint [([9,9,1,1],-150),([11,7,1,1],-560),([11,9],334)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x917760x1047210,fact4x918528x1047210,fact4x525312x1047210,by simp⟩

theorem fact4x2101248x4188842 : directEndpoint [13,9] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (790 : ℤ) := by
  refine certified_endpoint [([11,9],334),([13,7],456)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x525312x1047210,fact4x528384x1047210,by simp⟩

theorem fact4x14684160x16755370 : directEndpoint [13,9,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-3255 : ℤ) := by
  refine certified_endpoint [([11,9,1,1],-1044),([13,7,1,1],-1421),([13,9],790)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3671040x4188842,fact4x3674112x4188842,fact4x2101248x4188842,by simp⟩

theorem fact4x8404992x16755370 : directEndpoint [15,9] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1505 : ℤ) := by
  refine certified_endpoint [([13,9],790),([15,7],715)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2101248x4188842,fact4x2113536x4188842,by simp⟩

theorem fact4x58736640x67021482 : directEndpoint [15,9,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-7672 : ℤ) := by
  refine certified_endpoint [([13,9,1,1],-3255),([15,7,1,1],-2912),([15,9],1505)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14684160x16755370,fact4x14696448x16755370,fact4x8404992x16755370,by simp⟩

theorem fact4x524800x1026730 : directEndpoint [10,10] [2,2,2,2,2,2,2,2,1,1,1,1] = (28 : ℤ) := by
  decide +kernel

theorem fact4x3670528x4106922 : directEndpoint [10,10,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-294 : ℤ) := by
  refine certified_endpoint [([9,9,1,1],-70),([10,8,1,1],-336),([10,10],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x917760x1026730,fact4x918016x1026730,fact4x524800x1026730,by simp⟩

theorem fact4x2099200x4106922 : directEndpoint [12,10] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([10,10],28),([12,8],98)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x524800x1026730,fact4x526336x1026730,by simp⟩

theorem fact4x14682112x16427690 : directEndpoint [12,10,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-1260 : ℤ) := by
  refine certified_endpoint [([10,10,1,1],-294),([12,8,1,1],-840),([12,10],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3670528x4106922,fact4x3672064x4106922,fact4x2099200x4106922,by simp⟩

theorem fact4x8396800x16427690 : directEndpoint [14,10] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (312 : ℤ) := by
  refine certified_endpoint [([12,10],126),([14,8],186)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2099200x4106922,fact4x2105344x4106922,by simp⟩

theorem fact4x58728448x65710762 : directEndpoint [14,10,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-3300 : ℤ) := by
  refine certified_endpoint [([12,10,1,1],-1260),([14,8,1,1],-1728),([14,10],312)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14682112x16427690,fact4x14688256x16427690,fact4x8396800x16427690,by simp⟩

theorem fact4x524800x1043114 : directEndpoint [10,10] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (56 : ℤ) := by
  decide +kernel

theorem fact4x3670528x4172458 : directEndpoint [10,10,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-350 : ℤ) := by
  refine certified_endpoint [([9,9,1,1],-210),([10,8,1,1],-504),([10,10],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x917760x1043114,fact4x918016x1043114,fact4x524800x1043114,by simp⟩

theorem fact4x2099200x4172458 : directEndpoint [12,10] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (266 : ℤ) := by
  refine certified_endpoint [([10,10],56),([12,8],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x524800x1043114,fact4x526336x1043114,by simp⟩

theorem fact4x14682112x16689834 : directEndpoint [12,10,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-2016 : ℤ) := by
  refine certified_endpoint [([10,10,1,1],-350),([12,8,1,1],-1400),([12,10],266)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3670528x4172458,fact4x3672064x4172458,fact4x2099200x4172458,by simp⟩

theorem fact4x8396800x16689834 : directEndpoint [14,10] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (660 : ℤ) := by
  refine certified_endpoint [([12,10],266),([14,8],394)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2099200x4172458,fact4x2105344x4172458,by simp⟩

theorem fact4x58728448x66759338 : directEndpoint [14,10,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-5700 : ℤ) := by
  refine certified_endpoint [([12,10,1,1],-2016),([14,8,1,1],-3024),([14,10],660)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14682112x16689834,fact4x14688256x16689834,fact4x8396800x16689834,by simp⟩

theorem fact4x524800x961194 : directEndpoint [10,10] [2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact4x3670528x3844778 : directEndpoint [10,10,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([9,9,1,1],-210),([10,8,1,1],0),([10,10],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x917760x961194,fact4x918016x961194,fact4x524800x961194,by simp⟩

theorem fact4x2099200x3844778 : directEndpoint [12,10] [2,2,2,2,2,2,2,2,2,2,1,1] = (42 : ℤ) := by
  refine certified_endpoint [([10,10],0),([12,8],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x524800x961194,fact4x526336x961194,by simp⟩

theorem fact4x14682112x15379114 : directEndpoint [12,10,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([10,10,1,1],210),([12,8,1,1],-168),([12,10],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3670528x3844778,fact4x3672064x3844778,fact4x2099200x3844778,by simp⟩

theorem fact4x8396800x15379114 : directEndpoint [14,10] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (132 : ℤ) := by
  refine certified_endpoint [([12,10],42),([14,8],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2099200x3844778,fact4x2105344x3844778,by simp⟩

theorem fact4x58728448x61516458 : directEndpoint [14,10,1,1] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (-660 : ℤ) := by
  refine certified_endpoint [([12,10,1,1],0),([14,8,1,1],-528),([14,10],132)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14682112x15379114,fact4x14688256x15379114,fact4x8396800x15379114,by simp⟩

theorem fact4x2098176x4106922 : directEndpoint [11,11] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (42 : ℤ) := by
  refine certified_endpoint [([10,10],28),([11,9],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x524800x1026730,fact4x525312x1026730,by simp⟩

theorem fact4x14681088x16427690 : directEndpoint [11,11,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-288 : ℤ) := by
  refine certified_endpoint [([10,10,1,1],-294),([11,9,1,1],-540),([11,11],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3670528x4106922,fact4x3671040x4106922,fact4x2098176x4106922,by simp⟩

theorem fact4x8392704x16427690 : directEndpoint [13,11] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (216 : ℤ) := by
  refine certified_endpoint [([11,11],42),([13,9],174)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2098176x4106922,fact4x2101248x4106922,by simp⟩

theorem fact4x58724352x65710762 : directEndpoint [13,11,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-2079 : ℤ) := by
  refine certified_endpoint [([11,11,1,1],-288),([13,9,1,1],-1575),([13,11],216)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14681088x16427690,fact4x14684160x16427690,fact4x8392704x16427690,by simp⟩

theorem fact4x2098176x4172458 : directEndpoint [11,11] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (98 : ℤ) := by
  refine certified_endpoint [([10,10],56),([11,9],154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x524800x1043114,fact4x525312x1043114,by simp⟩

theorem fact4x14681088x16689834 : directEndpoint [11,11,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-792 : ℤ) := by
  refine certified_endpoint [([10,10,1,1],-350),([11,9,1,1],-1044),([11,11],98)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3670528x4172458,fact4x3671040x4172458,fact4x2098176x4172458,by simp⟩

theorem fact4x8392704x16689834 : directEndpoint [13,11] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (468 : ℤ) := by
  refine certified_endpoint [([11,11],98),([13,9],370)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2098176x4172458,fact4x2101248x4172458,by simp⟩

theorem fact4x58724352x66759338 : directEndpoint [13,11,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-4095 : ℤ) := by
  refine certified_endpoint [([11,11,1,1],-792),([13,9,1,1],-2835),([13,11],468)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14681088x16689834,fact4x14684160x16689834,fact4x8392704x16689834,by simp⟩

theorem fact4x2098176x3844778 : directEndpoint [11,11] [2,2,2,2,2,2,2,2,2,2,1,1] = (42 : ℤ) := by
  refine certified_endpoint [([10,10],0),([11,9],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x524800x961194,fact4x525312x961194,by simp⟩

theorem fact4x14681088x15379114 : directEndpoint [11,11,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-792 : ℤ) := by
  refine certified_endpoint [([10,10,1,1],210),([11,9,1,1],-540),([11,11],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3670528x3844778,fact4x3671040x3844778,fact4x2098176x3844778,by simp⟩

theorem fact4x8392704x15379114 : directEndpoint [13,11] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (132 : ℤ) := by
  refine certified_endpoint [([11,11],42),([13,9],90)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2098176x3844778,fact4x2101248x3844778,by simp⟩

theorem fact4x58724352x61516458 : directEndpoint [13,11,1,1] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (-2079 : ℤ) := by
  refine certified_endpoint [([11,11,1,1],-792),([13,9,1,1],-1155),([13,11],132)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14681088x15379114,fact4x14684160x15379114,fact4x8392704x15379114,by simp⟩

theorem fact4x524800x1047210 : directEndpoint [10,10] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (124 : ℤ) := by
  decide +kernel

theorem fact4x3670528x4188842 : directEndpoint [10,10,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-406 : ℤ) := by
  refine certified_endpoint [([9,9,1,1],-150),([10,8,1,1],-432),([10,10],124)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x917760x1047210,fact4x918016x1047210,fact4x524800x1047210,by simp⟩

theorem fact4x2098176x4188842 : directEndpoint [11,11] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (210 : ℤ) := by
  refine certified_endpoint [([10,10],124),([11,9],334)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x524800x1047210,fact4x525312x1047210,by simp⟩

theorem fact4x14681088x16755370 : directEndpoint [11,11,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-848 : ℤ) := by
  refine certified_endpoint [([10,10,1,1],-406),([11,9,1,1],-1044),([11,11],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3670528x4188842,fact4x3671040x4188842,fact4x2098176x4188842,by simp⟩

theorem fact4x8392704x16755370 : directEndpoint [13,11] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (1000 : ℤ) := by
  refine certified_endpoint [([11,11],210),([13,9],790)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2098176x4188842,fact4x2101248x4188842,by simp⟩

theorem fact4x58724352x67021482 : directEndpoint [13,11,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-5103 : ℤ) := by
  refine certified_endpoint [([11,11,1,1],-848),([13,9,1,1],-3255),([13,11],1000)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14681088x16755370,fact4x14684160x16755370,fact4x8392704x16755370,by simp⟩

private theorem ready35 : reuseEndpoint [(([17,7,1,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),-2706),(([17,7,1,1],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),-4386),(([17,7,1,1],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),-1386),(([17,7,1,1],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),-5250),(([17,7,1,1],[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]),1078),(([17,7,1,1],[2,2,2,2,2,2,2,2,2,2,2,2,2]),2574),(([16,8,1,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),-3168),(([16,8,1,1],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),-5688),(([16,8,1,1],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),-1188),(([16,8,1,1],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),-6804),(([15,9,1,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),-3520),(([15,9,1,1],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),-6160),(([15,9,1,1],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),-2200),(([15,9,1,1],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),-7672),(([14,10,1,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),-3300),(([14,10,1,1],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),-5700),(([14,10,1,1],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),-660),(([13,11,1,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),-2079),(([13,11,1,1],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),-4095),(([13,11,1,1],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),-2079),(([13,11,1,1],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),-5103)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x58785792x65710762,fact4x58785792x66759338,fact4x58785792x61516458,fact4x58785792x67021482,fact4x58785792x67087018,fact4x58785792x44739242,fact4x58753024x65710762,fact4x58753024x66759338,fact4x58753024x61516458,fact4x58753024x67021482,fact4x58736640x65710762,fact4x58736640x66759338,fact4x58736640x61516458,fact4x58736640x67021482,fact4x58728448x65710762,fact4x58728448x66759338,fact4x58728448x61516458,fact4x58724352x65710762,fact4x58724352x66759338,fact4x58724352x61516458,fact4x58724352x67021482,by simp⟩

theorem fact4x8390656x16427690 : directEndpoint [12,12] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([11,11],42),([12,10],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2098176x4106922,fact4x2099200x4106922,by simp⟩

theorem fact4x58722304x65710762 : directEndpoint [12,12,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-1056 : ℤ) := by
  refine certified_endpoint [([11,11,1,1],-288),([12,10,1,1],-1260),([12,12],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14681088x16427690,fact4x14682112x16427690,fact4x8390656x16427690,by simp⟩

theorem fact4x8390656x16689834 : directEndpoint [12,12] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (168 : ℤ) := by
  refine certified_endpoint [([11,11],98),([12,10],266)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2098176x4172458,fact4x2099200x4172458,by simp⟩

theorem fact4x58722304x66759338 : directEndpoint [12,12,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1392 : ℤ) := by
  refine certified_endpoint [([11,11,1,1],-792),([12,10,1,1],-2016),([12,12],168)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14681088x16689834,fact4x14682112x16689834,fact4x8390656x16689834,by simp⟩

theorem fact4x8390656x15379114 : directEndpoint [12,12] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([11,11],42),([12,10],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2098176x3844778,fact4x2099200x3844778,by simp⟩

theorem fact4x58722304x61516458 : directEndpoint [12,12,1,1] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (792 : ℤ) := by
  refine certified_endpoint [([11,11,1,1],-792),([12,10,1,1],0),([12,12],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14681088x15379114,fact4x14682112x15379114,fact4x8390656x15379114,by simp⟩

theorem fact4x2099200x4188842 : directEndpoint [12,10] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (574 : ℤ) := by
  refine certified_endpoint [([10,10],124),([12,8],450)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x524800x1047210,fact4x526336x1047210,by simp⟩

theorem fact4x14682112x16755370 : directEndpoint [12,10,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-2380 : ℤ) := by
  refine certified_endpoint [([10,10,1,1],-406),([12,8,1,1],-1400),([12,10],574)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3670528x4188842,fact4x3672064x4188842,fact4x2099200x4188842,by simp⟩

theorem fact4x8390656x16755370 : directEndpoint [12,12] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (364 : ℤ) := by
  refine certified_endpoint [([11,11],210),([12,10],574)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2098176x4188842,fact4x2099200x4188842,by simp⟩

theorem fact4x58722304x67021482 : directEndpoint [12,12,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-1896 : ℤ) := by
  refine certified_endpoint [([11,11,1,1],-848),([12,10,1,1],-2380),([12,12],364)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14681088x16755370,fact4x14682112x16755370,fact4x8390656x16755370,by simp⟩

theorem fact4x57472x65514 : directEndpoint [8,6,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (864 : ℤ) := by
  decide +kernel

theorem fact4x32896x65514 : directEndpoint [8,8] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (104 : ℤ) := by
  decide +kernel

theorem fact4x229504x262058 : directEndpoint [8,8,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (432 : ℤ) := by
  refine certified_endpoint [([7,7,1,1],328),([8,6,1,1],864),([8,8],104)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57408x65514,fact4x57472x65514,fact4x32896x65514,by simp⟩

theorem fact4x131328x262058 : directEndpoint [9,9] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (166 : ℤ) := by
  decide +kernel

theorem fact4x917760x1048234 : directEndpoint [9,9,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (510 : ℤ) := by
  refine certified_endpoint [([8,8,1,1],432),([9,7,1,1],1108),([9,9],166)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229504x262058,fact4x229632x262058,fact4x131328x262058,by simp⟩

theorem fact4x57856x65514 : directEndpoint [10,4,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (868 : ℤ) := by
  decide +kernel

theorem fact4x33280x65514 : directEndpoint [10,6] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (334 : ℤ) := by
  decide +kernel

theorem fact4x229888x262058 : directEndpoint [10,6,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1398 : ℤ) := by
  refine certified_endpoint [([8,6,1,1],864),([10,4,1,1],868),([10,6],334)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57472x65514,fact4x57856x65514,fact4x33280x65514,by simp⟩

theorem fact4x131584x262058 : directEndpoint [10,8] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (438 : ℤ) := by
  decide +kernel

theorem fact4x918016x1048234 : directEndpoint [10,8,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1392 : ℤ) := by
  refine certified_endpoint [([8,8,1,1],432),([10,6,1,1],1398),([10,8],438)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229504x262058,fact4x229888x262058,fact4x131584x262058,by simp⟩

theorem fact4x524800x1048234 : directEndpoint [10,10] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (272 : ℤ) := by
  decide +kernel

theorem fact4x3670528x4192938 : directEndpoint [10,10,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (610 : ℤ) := by
  refine certified_endpoint [([9,9,1,1],510),([10,8,1,1],1392),([10,10],272)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x917760x1048234,fact4x918016x1048234,fact4x524800x1048234,by simp⟩

theorem fact4x525312x1048234 : directEndpoint [11,9] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (730 : ℤ) := by
  decide +kernel

theorem fact4x3671040x4192938 : directEndpoint [11,9,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1620 : ℤ) := by
  refine certified_endpoint [([9,9,1,1],510),([11,7,1,1],1840),([11,9],730)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x917760x1048234,fact4x918528x1048234,fact4x525312x1048234,by simp⟩

theorem fact4x2098176x4192938 : directEndpoint [11,11] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (458 : ℤ) := by
  refine certified_endpoint [([10,10],272),([11,9],730)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x524800x1048234,fact4x525312x1048234,by simp⟩

theorem fact4x14681088x16771754 : directEndpoint [11,11,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (552 : ℤ) := by
  refine certified_endpoint [([10,10,1,1],610),([11,9,1,1],1620),([11,11],458)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3670528x4192938,fact4x3671040x4192938,fact4x2098176x4192938,by simp⟩

theorem fact4x59392x65514 : directEndpoint [12,2,1,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (242 : ℤ) := by
  decide +kernel

theorem fact4x34816x65514 : directEndpoint [12,4] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (198 : ℤ) := by
  decide +kernel

theorem fact4x231424x262058 : directEndpoint [12,4,1,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (912 : ℤ) := by
  refine certified_endpoint [([10,4,1,1],868),([12,2,1,1],242),([12,4],198)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57856x65514,fact4x59392x65514,fact4x34816x65514,by simp⟩

theorem fact4x133120x262058 : directEndpoint [12,6] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (532 : ℤ) := by
  decide +kernel

theorem fact4x919552x1048234 : directEndpoint [12,6,1,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1778 : ℤ) := by
  refine certified_endpoint [([10,6,1,1],1398),([12,4,1,1],912),([12,6],532)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229888x262058,fact4x231424x262058,fact4x133120x262058,by simp⟩

theorem fact4x526336x1048234 : directEndpoint [12,8] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (970 : ℤ) := by
  decide +kernel

theorem fact4x3672064x4192938 : directEndpoint [12,8,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (2200 : ℤ) := by
  refine certified_endpoint [([10,8,1,1],1392),([12,6,1,1],1778),([12,8],970)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x918016x1048234,fact4x919552x1048234,fact4x526336x1048234,by simp⟩

theorem fact4x2099200x4192938 : directEndpoint [12,10] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1242 : ℤ) := by
  refine certified_endpoint [([10,10],272),([12,8],970)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x524800x1048234,fact4x526336x1048234,by simp⟩

theorem fact4x14682112x16771754 : directEndpoint [12,10,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1568 : ℤ) := by
  refine certified_endpoint [([10,10,1,1],610),([12,8,1,1],2200),([12,10],1242)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3670528x4192938,fact4x3672064x4192938,fact4x2099200x4192938,by simp⟩

theorem fact4x8390656x16771754 : directEndpoint [12,12] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (784 : ℤ) := by
  refine certified_endpoint [([11,11],458),([12,10],1242)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2098176x4192938,fact4x2099200x4192938,by simp⟩

theorem fact4x58722304x67087018 : directEndpoint [12,12,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (232 : ℤ) := by
  refine certified_endpoint [([11,11,1,1],552),([12,10,1,1],1568),([12,12],784)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14681088x16771754,fact4x14682112x16771754,fact4x8390656x16771754,by simp⟩

theorem fact4x57472x43690 : directEndpoint [8,6,1,1] [2,2,2,2,2,2,2,2] = (-210 : ℤ) := by
  decide +kernel

theorem fact4x32896x43690 : directEndpoint [8,8] [2,2,2,2,2,2,2,2] = (70 : ℤ) := by
  decide +kernel

theorem fact4x229504x174762 : directEndpoint [8,8,1,1] [2,2,2,2,2,2,2,2,2] = (-504 : ℤ) := by
  refine certified_endpoint [([7,7,1,1],224),([8,6,1,1],-210),([8,8],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57408x43690,fact4x57472x43690,fact4x32896x43690,by simp⟩

theorem fact4x131328x174762 : directEndpoint [9,9] [2,2,2,2,2,2,2,2,2] = (-126 : ℤ) := by
  decide +kernel

theorem fact4x917760x699050 : directEndpoint [9,9,1,1] [2,2,2,2,2,2,2,2,2,2] = (1050 : ℤ) := by
  refine certified_endpoint [([8,8,1,1],-504),([9,7,1,1],420),([9,9],-126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229504x174762,fact4x229632x174762,fact4x131328x174762,by simp⟩

theorem fact4x57856x43690 : directEndpoint [10,4,1,1] [2,2,2,2,2,2,2,2] = (-112 : ℤ) := by
  decide +kernel

theorem fact4x33280x43690 : directEndpoint [10,6] [2,2,2,2,2,2,2,2] = (56 : ℤ) := by
  decide +kernel

theorem fact4x229888x174762 : directEndpoint [10,6,1,1] [2,2,2,2,2,2,2,2,2] = (-378 : ℤ) := by
  refine certified_endpoint [([8,6,1,1],-210),([10,4,1,1],-112),([10,6],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57472x43690,fact4x57856x43690,fact4x33280x43690,by simp⟩

theorem fact4x131584x174762 : directEndpoint [10,8] [2,2,2,2,2,2,2,2,2] = (126 : ℤ) := by
  decide +kernel

theorem fact4x918016x699050 : directEndpoint [10,8,1,1] [2,2,2,2,2,2,2,2,2,2] = (-1008 : ℤ) := by
  refine certified_endpoint [([8,8,1,1],-504),([10,6,1,1],-378),([10,8],126)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229504x174762,fact4x229888x174762,fact4x131584x174762,by simp⟩

theorem fact4x524800x699050 : directEndpoint [10,10] [2,2,2,2,2,2,2,2,2,2] = (252 : ℤ) := by
  decide +kernel

theorem fact4x3670528x2796202 : directEndpoint [10,10,1,1] [2,2,2,2,2,2,2,2,2,2,2] = (-2310 : ℤ) := by
  refine certified_endpoint [([9,9,1,1],1050),([10,8,1,1],-1008),([10,10],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x917760x699050,fact4x918016x699050,fact4x524800x699050,by simp⟩

theorem fact4x525312x699050 : directEndpoint [11,9] [2,2,2,2,2,2,2,2,2,2] = (-210 : ℤ) := by
  decide +kernel

theorem fact4x3671040x2796202 : directEndpoint [11,9,1,1] [2,2,2,2,2,2,2,2,2,2,2] = (1980 : ℤ) := by
  refine certified_endpoint [([9,9,1,1],1050),([11,7,1,1],720),([11,9],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x917760x699050,fact4x918528x699050,fact4x525312x699050,by simp⟩

theorem fact4x2098176x2796202 : directEndpoint [11,11] [2,2,2,2,2,2,2,2,2,2,2] = (-462 : ℤ) := by
  refine certified_endpoint [([10,10],252),([11,9],-210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x524800x699050,fact4x525312x699050,by simp⟩

theorem fact4x14681088x11184810 : directEndpoint [11,11,1,1] [2,2,2,2,2,2,2,2,2,2,2,2] = (4752 : ℤ) := by
  refine certified_endpoint [([10,10,1,1],-2310),([11,9,1,1],1980),([11,11],-462)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3670528x2796202,fact4x3671040x2796202,fact4x2098176x2796202,by simp⟩

theorem fact4x59392x43690 : directEndpoint [12,2,1,1] [2,2,2,2,2,2,2,2] = (-28 : ℤ) := by
  decide +kernel

theorem fact4x34816x43690 : directEndpoint [12,4] [2,2,2,2,2,2,2,2] = (28 : ℤ) := by
  decide +kernel

theorem fact4x231424x174762 : directEndpoint [12,4,1,1] [2,2,2,2,2,2,2,2,2] = (-168 : ℤ) := by
  refine certified_endpoint [([10,4,1,1],-112),([12,2,1,1],-28),([12,4],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x57856x43690,fact4x59392x43690,fact4x34816x43690,by simp⟩

theorem fact4x133120x174762 : directEndpoint [12,6] [2,2,2,2,2,2,2,2,2] = (84 : ℤ) := by
  decide +kernel

theorem fact4x919552x699050 : directEndpoint [12,6,1,1] [2,2,2,2,2,2,2,2,2,2] = (-630 : ℤ) := by
  refine certified_endpoint [([10,6,1,1],-378),([12,4,1,1],-168),([12,6],84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x229888x174762,fact4x231424x174762,fact4x133120x174762,by simp⟩

theorem fact4x526336x699050 : directEndpoint [12,8] [2,2,2,2,2,2,2,2,2,2] = (210 : ℤ) := by
  decide +kernel

theorem fact4x3672064x2796202 : directEndpoint [12,8,1,1] [2,2,2,2,2,2,2,2,2,2,2] = (-1848 : ℤ) := by
  refine certified_endpoint [([10,8,1,1],-1008),([12,6,1,1],-630),([12,8],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x918016x699050,fact4x919552x699050,fact4x526336x699050,by simp⟩

theorem fact4x2099200x2796202 : directEndpoint [12,10] [2,2,2,2,2,2,2,2,2,2,2] = (462 : ℤ) := by
  refine certified_endpoint [([10,10],252),([12,8],210)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x524800x699050,fact4x526336x699050,by simp⟩

theorem fact4x14682112x11184810 : directEndpoint [12,10,1,1] [2,2,2,2,2,2,2,2,2,2,2,2] = (-4620 : ℤ) := by
  refine certified_endpoint [([10,10,1,1],-2310),([12,8,1,1],-1848),([12,10],462)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3670528x2796202,fact4x3672064x2796202,fact4x2099200x2796202,by simp⟩

theorem fact4x8390656x11184810 : directEndpoint [12,12] [2,2,2,2,2,2,2,2,2,2,2,2] = (924 : ℤ) := by
  refine certified_endpoint [([11,11],-462),([12,10],462)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2098176x2796202,fact4x2099200x2796202,by simp⟩

theorem fact4x58722304x44739242 : directEndpoint [12,12,1,1] [2,2,2,2,2,2,2,2,2,2,2,2,2] = (-10296 : ℤ) := by
  refine certified_endpoint [([11,11,1,1],4752),([12,10,1,1],-4620),([12,12],924)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x14681088x11184810,fact4x14682112x11184810,fact4x8390656x11184810,by simp⟩

private theorem ready36 : reuseEndpoint [(([12,12,1,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),-1056),(([12,12,1,1],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),-1392),(([12,12,1,1],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),792),(([12,12,1,1],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),-1896),(([12,12,1,1],[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]),232),(([12,12,1,1],[2,2,2,2,2,2,2,2,2,2,2,2,2]),-10296)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x58722304x65710762,fact4x58722304x66759338,fact4x58722304x61516458,fact4x58722304x67021482,fact4x58722304x67087018,fact4x58722304x44739242,by simp⟩

theorem fact4x12864x16042 : directEndpoint [7,3,3,1] [2,2,2,2,2,1,1,1,1] = (-57 : ℤ) := by
  decide +kernel

theorem fact4x13568x16042 : directEndpoint [9,2,2,1] [2,2,2,2,2,1,1,1,1] = (26 : ℤ) := by
  decide +kernel

theorem fact4x14592x16042 : directEndpoint [9,3,1,1] [2,2,2,2,2,1,1,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem fact4x51456x64170 : directEndpoint [9,3,3,1] [2,2,2,2,2,2,1,1,1,1] = (-128 : ℤ) := by
  refine certified_endpoint [([7,3,3,1],-57),([9,2,2,1],26),([9,3,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x12864x16042,fact4x13568x16042,fact4x14592x16042,by simp⟩

theorem fact4x54272x64170 : directEndpoint [11,2,2,1] [2,2,2,2,2,2,1,1,1,1] = (40 : ℤ) := by
  decide +kernel

theorem fact4x205824x256682 : directEndpoint [11,3,3,1] [2,2,2,2,2,2,2,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([9,3,3,1],-128),([11,2,2,1],40),([11,3,1,1],-72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x51456x64170,fact4x54272x64170,fact4x58368x64170,by simp⟩

theorem fact4x217088x256682 : directEndpoint [13,2,2,1] [2,2,2,2,2,2,2,1,1,1,1] = (57 : ℤ) := by
  decide +kernel

theorem fact4x823296x1026730 : directEndpoint [13,3,3,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (-402 : ℤ) := by
  refine certified_endpoint [([11,3,3,1],-240),([13,2,2,1],57),([13,3,1,1],-105)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x205824x256682,fact4x217088x256682,fact4x233472x256682,by simp⟩

theorem fact4x868352x1026730 : directEndpoint [15,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (77 : ℤ) := by
  refine certified_endpoint [([13,2,2,1],57),([15,1,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x217088x256682,fact4x245760x256682,by simp⟩

theorem fact4x3293184x4106922 : directEndpoint [15,3,3,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-623 : ℤ) := by
  refine certified_endpoint [([13,3,3,1],-402),([15,2,2,1],77),([15,3,1,1],-144)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x823296x1026730,fact4x868352x1026730,fact4x933888x1026730,by simp⟩

theorem fact4x3473408x4106922 : directEndpoint [17,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (100 : ℤ) := by
  refine certified_endpoint [([15,2,2,1],77),([17,1,1,1],-23)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x868352x1026730,fact4x983040x1026730,by simp⟩

theorem fact4x13172736x16427690 : directEndpoint [17,3,3,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-912 : ℤ) := by
  refine certified_endpoint [([15,3,3,1],-623),([17,2,2,1],100),([17,3,1,1],-189)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3293184x4106922,fact4x3473408x4106922,fact4x3735552x4106922,by simp⟩

theorem fact4x3932160x4106922 : directEndpoint [19,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (-26 : ℤ) := by
  decide +kernel

theorem fact4x13893632x16427690 : directEndpoint [19,2,2,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([17,2,2,1],100),([19,1,1,1],-26)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3473408x4106922,fact4x3932160x4106922,by simp⟩

theorem fact4x2359296x4106922 : directEndpoint [19,3] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (25 : ℤ) := by
  decide +kernel

theorem fact4x14942208x16427690 : directEndpoint [19,3,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([17,3,1,1],-189),([19,1,1,1],-26),([19,3],25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3735552x4106922,fact4x3932160x4106922,fact4x2359296x4106922,by simp⟩

theorem fact4x52690944x65710762 : directEndpoint [19,3,3,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (-1278 : ℤ) := by
  refine certified_endpoint [([17,3,3,1],-912),([19,2,2,1],126),([19,3,1,1],-240)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x13172736x16427690,fact4x13893632x16427690,fact4x14942208x16427690,by simp⟩

theorem fact4x12864x16298 : directEndpoint [7,3,3,1] [2,2,2,2,1,1,1,1,1,1] = (3 : ℤ) := by
  decide +kernel

theorem fact4x13568x16298 : directEndpoint [9,2,2,1] [2,2,2,2,1,1,1,1,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem fact4x14592x16298 : directEndpoint [9,3,1,1] [2,2,2,2,1,1,1,1,1,1] = (-49 : ℤ) := by
  decide +kernel

theorem fact4x51456x65194 : directEndpoint [9,3,3,1] [2,2,2,2,2,1,1,1,1,1,1] = (-36 : ℤ) := by
  refine certified_endpoint [([7,3,3,1],3),([9,2,2,1],-10),([9,3,1,1],-49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x12864x16298,fact4x13568x16298,fact4x14592x16298,by simp⟩

theorem fact4x54272x65194 : directEndpoint [11,2,2,1] [2,2,2,2,2,1,1,1,1,1,1] = (0 : ℤ) := by
  decide +kernel

theorem fact4x205824x260778 : directEndpoint [11,3,3,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-120 : ℤ) := by
  refine certified_endpoint [([9,3,3,1],-36),([11,2,2,1],0),([11,3,1,1],-84)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x51456x65194,fact4x54272x65194,fact4x58368x65194,by simp⟩

theorem fact4x217088x260778 : directEndpoint [13,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem fact4x823296x1043114 : directEndpoint [13,3,3,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-264 : ℤ) := by
  refine certified_endpoint [([11,3,3,1],-120),([13,2,2,1],15),([13,3,1,1],-129)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x205824x260778,fact4x217088x260778,fact4x233472x260778,by simp⟩

theorem fact4x868352x1043114 : directEndpoint [15,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (35 : ℤ) := by
  refine certified_endpoint [([13,2,2,1],15),([15,1,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x217088x260778,fact4x245760x260778,by simp⟩

theorem fact4x3293184x4172458 : directEndpoint [15,3,3,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-483 : ℤ) := by
  refine certified_endpoint [([13,3,3,1],-264),([15,2,2,1],35),([15,3,1,1],-184)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x823296x1043114,fact4x868352x1043114,fact4x933888x1043114,by simp⟩

theorem fact4x3473408x4172458 : directEndpoint [17,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([15,2,2,1],35),([17,1,1,1],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x868352x1043114,fact4x983040x1043114,by simp⟩

theorem fact4x13172736x16689834 : directEndpoint [17,3,3,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-792 : ℤ) := by
  refine certified_endpoint [([15,3,3,1],-483),([17,2,2,1],60),([17,3,1,1],-249)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3293184x4172458,fact4x3473408x4172458,fact4x3735552x4172458,by simp⟩

theorem fact4x3932160x4172458 : directEndpoint [19,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-30 : ℤ) := by
  decide +kernel

theorem fact4x13893632x16689834 : directEndpoint [19,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (90 : ℤ) := by
  refine certified_endpoint [([17,2,2,1],60),([19,1,1,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3473408x4172458,fact4x3932160x4172458,by simp⟩

theorem fact4x2359296x4172458 : directEndpoint [19,3] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (45 : ℤ) := by
  decide +kernel

theorem fact4x14942208x16689834 : directEndpoint [19,3,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-324 : ℤ) := by
  refine certified_endpoint [([17,3,1,1],-249),([19,1,1,1],-30),([19,3],45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3735552x4172458,fact4x3932160x4172458,fact4x2359296x4172458,by simp⟩

theorem fact4x52690944x66759338 : directEndpoint [19,3,3,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (-1206 : ℤ) := by
  refine certified_endpoint [([17,3,3,1],-792),([19,2,2,1],90),([19,3,1,1],-324)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x13172736x16689834,fact4x13893632x16689834,fact4x14942208x16689834,by simp⟩

theorem fact4x12864x15018 : directEndpoint [7,3,3,1] [2,2,2,2,2,2,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem fact4x13568x15018 : directEndpoint [9,2,2,1] [2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact4x14592x15018 : directEndpoint [9,3,1,1] [2,2,2,2,2,2,1,1] = (-25 : ℤ) := by
  decide +kernel

theorem fact4x51456x60074 : directEndpoint [9,3,3,1] [2,2,2,2,2,2,2,1,1] = (-84 : ℤ) := by
  refine certified_endpoint [([7,3,3,1],-45),([9,2,2,1],14),([9,3,1,1],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x12864x15018,fact4x13568x15018,fact4x14592x15018,by simp⟩

theorem fact4x54272x60074 : directEndpoint [11,2,2,1] [2,2,2,2,2,2,2,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact4x205824x240298 : directEndpoint [11,3,3,1] [2,2,2,2,2,2,2,2,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([9,3,3,1],-84),([11,2,2,1],20),([11,3,1,1],-36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x51456x60074,fact4x54272x60074,fact4x58368x60074,by simp⟩

theorem fact4x217088x240298 : directEndpoint [13,2,2,1] [2,2,2,2,2,2,2,2,1,1] = (27 : ℤ) := by
  decide +kernel

theorem fact4x823296x961194 : directEndpoint [13,3,3,1] [2,2,2,2,2,2,2,2,2,1,1] = (-216 : ℤ) := by
  refine certified_endpoint [([11,3,3,1],-140),([13,2,2,1],27),([13,3,1,1],-49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x205824x240298,fact4x217088x240298,fact4x233472x240298,by simp⟩

theorem fact4x868352x961194 : directEndpoint [15,2,2,1] [2,2,2,2,2,2,2,2,2,1,1] = (35 : ℤ) := by
  refine certified_endpoint [([13,2,2,1],27),([15,1,1,1],-8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x217088x240298,fact4x245760x240298,by simp⟩

theorem fact4x3293184x3844778 : directEndpoint [15,3,3,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-315 : ℤ) := by
  refine certified_endpoint [([13,3,3,1],-216),([15,2,2,1],35),([15,3,1,1],-64)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x823296x961194,fact4x868352x961194,fact4x933888x961194,by simp⟩

theorem fact4x3473408x3844778 : directEndpoint [17,2,2,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (44 : ℤ) := by
  refine certified_endpoint [([15,2,2,1],35),([17,1,1,1],-9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x868352x961194,fact4x983040x961194,by simp⟩

theorem fact4x13172736x15379114 : directEndpoint [17,3,3,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-440 : ℤ) := by
  refine certified_endpoint [([15,3,3,1],-315),([17,2,2,1],44),([17,3,1,1],-81)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3293184x3844778,fact4x3473408x3844778,fact4x3735552x3844778,by simp⟩

theorem fact4x3932160x3844778 : directEndpoint [19,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (-10 : ℤ) := by
  decide +kernel

theorem fact4x13893632x15379114 : directEndpoint [19,2,2,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (54 : ℤ) := by
  refine certified_endpoint [([17,2,2,1],44),([19,1,1,1],-10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3473408x3844778,fact4x3932160x3844778,by simp⟩

theorem fact4x2359296x3844778 : directEndpoint [19,3] [2,2,2,2,2,2,2,2,2,2,1,1] = (9 : ℤ) := by
  decide +kernel

theorem fact4x14942208x15379114 : directEndpoint [19,3,1,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (-100 : ℤ) := by
  refine certified_endpoint [([17,3,1,1],-81),([19,1,1,1],-10),([19,3],9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3735552x3844778,fact4x3932160x3844778,fact4x2359296x3844778,by simp⟩

theorem fact4x52690944x61516458 : directEndpoint [19,3,3,1] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (-594 : ℤ) := by
  refine certified_endpoint [([17,3,3,1],-440),([19,2,2,1],54),([19,3,1,1],-100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x13172736x15379114,fact4x13893632x15379114,fact4x14942208x15379114,by simp⟩

theorem fact4x12864x16362 : directEndpoint [7,3,3,1] [2,2,2,1,1,1,1,1,1,1,1] = (63 : ℤ) := by
  decide +kernel

theorem fact4x13568x16362 : directEndpoint [9,2,2,1] [2,2,2,1,1,1,1,1,1,1,1] = (-14 : ℤ) := by
  decide +kernel

theorem fact4x14592x16362 : directEndpoint [9,3,1,1] [2,2,2,1,1,1,1,1,1,1,1] = (35 : ℤ) := by
  decide +kernel

theorem fact4x51456x65450 : directEndpoint [9,3,3,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([7,3,3,1],63),([9,2,2,1],-14),([9,3,1,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x12864x16362,fact4x13568x16362,fact4x14592x16362,by simp⟩

theorem fact4x54272x65450 : directEndpoint [11,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  decide +kernel

theorem fact4x205824x261802 : directEndpoint [11,3,3,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([9,3,3,1],112),([11,2,2,1],-28),([11,3,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x51456x65450,fact4x54272x65450,fact4x58368x65450,by simp⟩

theorem fact4x217088x261802 : directEndpoint [13,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem fact4x823296x1047210 : directEndpoint [13,3,3,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([11,3,3,1],140),([13,2,2,1],-35),([13,3,1,1],-49)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x205824x261802,fact4x217088x261802,fact4x233472x261802,by simp⟩

theorem fact4x868352x1047210 : directEndpoint [15,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-35 : ℤ) := by
  refine certified_endpoint [([13,2,2,1],-35),([15,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x217088x261802,fact4x245760x261802,by simp⟩

theorem fact4x3293184x4188842 : directEndpoint [15,3,3,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (49 : ℤ) := by
  refine certified_endpoint [([13,3,3,1],126),([15,2,2,1],-35),([15,3,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x823296x1047210,fact4x868352x1047210,fact4x933888x1047210,by simp⟩

theorem fact4x3473408x4188842 : directEndpoint [17,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-28 : ℤ) := by
  refine certified_endpoint [([15,2,2,1],-35),([17,1,1,1],-7)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x868352x1047210,fact4x983040x1047210,by simp⟩

theorem fact4x13172736x16755370 : directEndpoint [17,3,3,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-112 : ℤ) := by
  refine certified_endpoint [([15,3,3,1],49),([17,2,2,1],-28),([17,3,1,1],-189)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3293184x4188842,fact4x3473408x4188842,fact4x3735552x4188842,by simp⟩

theorem fact4x3932160x4188842 : directEndpoint [19,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-14 : ℤ) := by
  decide +kernel

theorem fact4x13893632x16755370 : directEndpoint [19,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-14 : ℤ) := by
  refine certified_endpoint [([17,2,2,1],-28),([19,1,1,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3473408x4188842,fact4x3932160x4188842,by simp⟩

theorem fact4x2359296x4188842 : directEndpoint [19,3] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (77 : ℤ) := by
  decide +kernel

theorem fact4x14942208x16755370 : directEndpoint [19,3,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-280 : ℤ) := by
  refine certified_endpoint [([17,3,1,1],-189),([19,1,1,1],-14),([19,3],77)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3735552x4188842,fact4x3932160x4188842,fact4x2359296x4188842,by simp⟩

theorem fact4x52690944x67021482 : directEndpoint [19,3,3,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1] = (-378 : ℤ) := by
  refine certified_endpoint [([17,3,3,1],-112),([19,2,2,1],-14),([19,3,1,1],-280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x13172736x16755370,fact4x13893632x16755370,fact4x14942208x16755370,by simp⟩

theorem fact4x12864x16378 : directEndpoint [7,3,3,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (387 : ℤ) := by
  decide +kernel

theorem fact4x13568x16378 : directEndpoint [9,2,2,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (366 : ℤ) := by
  decide +kernel

theorem fact4x14592x16378 : directEndpoint [9,3,1,1] [2,2,1,1,1,1,1,1,1,1,1,1] = (567 : ℤ) := by
  decide +kernel

theorem fact4x51456x65514 : directEndpoint [9,3,3,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (588 : ℤ) := by
  refine certified_endpoint [([7,3,3,1],387),([9,2,2,1],366),([9,3,1,1],567)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x12864x16378,fact4x13568x16378,fact4x14592x16378,by simp⟩

theorem fact4x54272x65514 : directEndpoint [11,2,2,1] [2,2,2,1,1,1,1,1,1,1,1,1,1] = (300 : ℤ) := by
  decide +kernel

theorem fact4x205824x262058 : directEndpoint [11,3,3,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (828 : ℤ) := by
  refine certified_endpoint [([9,3,3,1],588),([11,2,2,1],300),([11,3,1,1],540)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x51456x65514,fact4x54272x65514,fact4x58368x65514,by simp⟩

theorem fact4x217088x262058 : directEndpoint [13,2,2,1] [2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (243 : ℤ) := by
  decide +kernel

theorem fact4x823296x1048234 : directEndpoint [13,3,3,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1080 : ℤ) := by
  refine certified_endpoint [([11,3,3,1],828),([13,2,2,1],243),([13,3,1,1],495)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x205824x262058,fact4x217088x262058,fact4x233472x262058,by simp⟩

theorem fact4x868352x1048234 : directEndpoint [15,2,2,1] [2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (195 : ℤ) := by
  refine certified_endpoint [([13,2,2,1],243),([15,1,1,1],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x217088x262058,fact4x245760x262058,by simp⟩

theorem fact4x3293184x4192938 : directEndpoint [15,3,3,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1317 : ℤ) := by
  refine certified_endpoint [([13,3,3,1],1080),([15,2,2,1],195),([15,3,1,1],432)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x823296x1048234,fact4x868352x1048234,fact4x933888x1048234,by simp⟩

theorem fact4x3473408x4192938 : directEndpoint [17,2,2,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (156 : ℤ) := by
  refine certified_endpoint [([15,2,2,1],195),([17,1,1,1],39)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x868352x1048234,fact4x983040x1048234,by simp⟩

theorem fact4x13172736x16771754 : directEndpoint [17,3,3,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1512 : ℤ) := by
  refine certified_endpoint [([15,3,3,1],1317),([17,2,2,1],156),([17,3,1,1],351)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3293184x4192938,fact4x3473408x4192938,fact4x3735552x4192938,by simp⟩

theorem fact4x3932160x4192938 : directEndpoint [19,1,1,1] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem fact4x13893632x16771754 : directEndpoint [19,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (126 : ℤ) := by
  refine certified_endpoint [([17,2,2,1],156),([19,1,1,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3473408x4192938,fact4x3932160x4192938,by simp⟩

theorem fact4x2359296x4192938 : directEndpoint [19,3] [2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (129 : ℤ) := by
  decide +kernel

theorem fact4x14942208x16771754 : directEndpoint [19,3,1,1] [2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (252 : ℤ) := by
  refine certified_endpoint [([17,3,1,1],351),([19,1,1,1],30),([19,3],129)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3735552x4192938,fact4x3932160x4192938,fact4x2359296x4192938,by simp⟩

theorem fact4x52690944x67087018 : directEndpoint [19,3,3,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1] = (1638 : ℤ) := by
  refine certified_endpoint [([17,3,3,1],1512),([19,2,2,1],126),([19,3,1,1],252)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x13172736x16771754,fact4x13893632x16771754,fact4x14942208x16771754,by simp⟩

theorem fact4x12864x10922 : directEndpoint [7,3,3,1] [2,2,2,2,2,2,2] = (63 : ℤ) := by
  decide +kernel

theorem fact4x13568x10922 : directEndpoint [9,2,2,1] [2,2,2,2,2,2,2] = (-14 : ℤ) := by
  decide +kernel

theorem fact4x14592x10922 : directEndpoint [9,3,1,1] [2,2,2,2,2,2,2] = (35 : ℤ) := by
  decide +kernel

theorem fact4x51456x43690 : directEndpoint [9,3,3,1] [2,2,2,2,2,2,2,2] = (112 : ℤ) := by
  refine certified_endpoint [([7,3,3,1],63),([9,2,2,1],-14),([9,3,1,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x12864x10922,fact4x13568x10922,fact4x14592x10922,by simp⟩

theorem fact4x54272x43690 : directEndpoint [11,2,2,1] [2,2,2,2,2,2,2,2] = (-20 : ℤ) := by
  decide +kernel

theorem fact4x205824x174762 : directEndpoint [11,3,3,1] [2,2,2,2,2,2,2,2,2] = (180 : ℤ) := by
  refine certified_endpoint [([9,3,3,1],112),([11,2,2,1],-20),([11,3,1,1],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x51456x43690,fact4x54272x43690,fact4x58368x43690,by simp⟩

theorem fact4x217088x174762 : directEndpoint [13,2,2,1] [2,2,2,2,2,2,2,2,2] = (-27 : ℤ) := by
  decide +kernel

theorem fact4x823296x699050 : directEndpoint [13,3,3,1] [2,2,2,2,2,2,2,2,2,2] = (270 : ℤ) := by
  refine certified_endpoint [([11,3,3,1],180),([13,2,2,1],-27),([13,3,1,1],63)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x205824x174762,fact4x217088x174762,fact4x233472x174762,by simp⟩

theorem fact4x868352x699050 : directEndpoint [15,2,2,1] [2,2,2,2,2,2,2,2,2,2] = (-35 : ℤ) := by
  refine certified_endpoint [([13,2,2,1],-27),([15,1,1,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x217088x174762,fact4x245760x174762,by simp⟩

theorem fact4x3293184x2796202 : directEndpoint [15,3,3,1] [2,2,2,2,2,2,2,2,2,2,2] = (385 : ℤ) := by
  refine certified_endpoint [([13,3,3,1],270),([15,2,2,1],-35),([15,3,1,1],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x823296x699050,fact4x868352x699050,fact4x933888x699050,by simp⟩

theorem fact4x3473408x2796202 : directEndpoint [17,2,2,1] [2,2,2,2,2,2,2,2,2,2,2] = (-44 : ℤ) := by
  refine certified_endpoint [([15,2,2,1],-35),([17,1,1,1],9)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x868352x699050,fact4x983040x699050,by simp⟩

theorem fact4x13172736x11184810 : directEndpoint [17,3,3,1] [2,2,2,2,2,2,2,2,2,2,2,2] = (528 : ℤ) := by
  refine certified_endpoint [([15,3,3,1],385),([17,2,2,1],-44),([17,3,1,1],99)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3293184x2796202,fact4x3473408x2796202,fact4x3735552x2796202,by simp⟩

theorem fact4x3932160x2796202 : directEndpoint [19,1,1,1] [2,2,2,2,2,2,2,2,2,2,2] = (10 : ℤ) := by
  decide +kernel

theorem fact4x13893632x11184810 : directEndpoint [19,2,2,1] [2,2,2,2,2,2,2,2,2,2,2,2] = (-54 : ℤ) := by
  refine certified_endpoint [([17,2,2,1],-44),([19,1,1,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3473408x2796202,fact4x3932160x2796202,by simp⟩

theorem fact4x2359296x2796202 : directEndpoint [19,3] [2,2,2,2,2,2,2,2,2,2,2] = (-11 : ℤ) := by
  decide +kernel

theorem fact4x14942208x11184810 : directEndpoint [19,3,1,1] [2,2,2,2,2,2,2,2,2,2,2,2] = (120 : ℤ) := by
  refine certified_endpoint [([17,3,1,1],99),([19,1,1,1],10),([19,3],-11)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3735552x2796202,fact4x3932160x2796202,fact4x2359296x2796202,by simp⟩

theorem fact4x52690944x44739242 : directEndpoint [19,3,3,1] [2,2,2,2,2,2,2,2,2,2,2,2,2] = (702 : ℤ) := by
  refine certified_endpoint [([17,3,3,1],528),([19,2,2,1],-54),([19,3,1,1],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x13172736x11184810,fact4x13893632x11184810,fact4x14942208x11184810,by simp⟩

private theorem ready40 : reuseEndpoint [(([19,3,3,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),-1278),(([19,3,3,1],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),-1206),(([19,3,3,1],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),-594),(([19,3,3,1],[2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1]),-378),(([19,3,3,1],[2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1]),1638),(([19,3,3,1],[2,2,2,2,2,2,2,2,2,2,2,2,2]),702)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x52690944x65710762,fact4x52690944x66759338,fact4x52690944x61516458,fact4x52690944x67021482,fact4x52690944x67087018,fact4x52690944x44739242,by simp⟩

theorem fact4x12560x16042 : directEndpoint [5,4,4,1] [2,2,2,2,2,1,1,1,1] = (25 : ℤ) := by
  decide +kernel

theorem fact4x13376x16042 : directEndpoint [7,4,2,1] [2,2,2,2,2,1,1,1,1] = (22 : ℤ) := by
  decide +kernel

theorem fact4x50240x64170 : directEndpoint [7,4,4,1] [2,2,2,2,2,2,1,1,1,1] = (104 : ℤ) := by
  refine certified_endpoint [([5,4,4,1],25),([7,3,3,1],-57),([7,4,2,1],22)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x12560x16042,fact4x12864x16042,fact4x13376x16042,by simp⟩

theorem fact4x53504x64170 : directEndpoint [9,4,2,1] [2,2,2,2,2,2,1,1,1,1] = (48 : ℤ) := by
  decide +kernel

theorem fact4x200960x256682 : directEndpoint [9,4,4,1] [2,2,2,2,2,2,2,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([7,4,4,1],104),([9,3,3,1],-128),([9,4,2,1],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x50240x64170,fact4x51456x64170,fact4x53504x64170,by simp⟩

theorem fact4x214016x256682 : directEndpoint [11,4,2,1] [2,2,2,2,2,2,2,1,1,1,1] = (88 : ℤ) := by
  refine certified_endpoint [([9,4,2,1],48),([11,2,2,1],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x53504x64170,fact4x54272x64170,by simp⟩

theorem fact4x803840x1026730 : directEndpoint [11,4,4,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (608 : ℤ) := by
  refine certified_endpoint [([9,4,4,1],280),([11,3,3,1],-240),([11,4,2,1],88)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x200960x256682,fact4x205824x256682,fact4x214016x256682,by simp⟩

theorem fact4x856064x1026730 : directEndpoint [13,4,2,1] [2,2,2,2,2,2,2,2,1,1,1,1] = (145 : ℤ) := by
  refine certified_endpoint [([11,4,2,1],88),([13,2,2,1],57)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x214016x256682,fact4x217088x256682,by simp⟩

theorem fact4x3215360x4106922 : directEndpoint [13,4,4,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (1155 : ℤ) := by
  refine certified_endpoint [([11,4,4,1],608),([13,3,3,1],-402),([13,4,2,1],145)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x803840x1026730,fact4x823296x1026730,fact4x856064x1026730,by simp⟩

theorem fact4x3424256x4106922 : directEndpoint [15,4,2,1] [2,2,2,2,2,2,2,2,2,1,1,1,1] = (222 : ℤ) := by
  refine certified_endpoint [([13,4,2,1],145),([15,2,2,1],77)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x856064x1026730,fact4x868352x1026730,by simp⟩

theorem fact4x12861440x16427690 : directEndpoint [15,4,4,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (2000 : ℤ) := by
  refine certified_endpoint [([13,4,4,1],1155),([15,3,3,1],-623),([15,4,2,1],222)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3215360x4106922,fact4x3293184x4106922,fact4x3424256x4106922,by simp⟩

theorem fact4x13697024x16427690 : directEndpoint [17,4,2,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (322 : ℤ) := by
  refine certified_endpoint [([15,4,2,1],222),([17,2,2,1],100)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3424256x4106922,fact4x3473408x4106922,by simp⟩

theorem fact4x51445760x65710762 : directEndpoint [17,4,4,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1,1] = (3234 : ℤ) := by
  refine certified_endpoint [([15,4,4,1],2000),([17,3,3,1],-912),([17,4,2,1],322)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x12861440x16427690,fact4x13172736x16427690,fact4x13697024x16427690,by simp⟩

theorem fact4x12560x16298 : directEndpoint [5,4,4,1] [2,2,2,2,1,1,1,1,1,1] = (-27 : ℤ) := by
  decide +kernel

theorem fact4x13376x16298 : directEndpoint [7,4,2,1] [2,2,2,2,1,1,1,1,1,1] = (-30 : ℤ) := by
  decide +kernel

theorem fact4x50240x65194 : directEndpoint [7,4,4,1] [2,2,2,2,2,1,1,1,1,1,1] = (-60 : ℤ) := by
  refine certified_endpoint [([5,4,4,1],-27),([7,3,3,1],3),([7,4,2,1],-30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x12560x16298,fact4x12864x16298,fact4x13376x16298,by simp⟩

theorem fact4x53504x65194 : directEndpoint [9,4,2,1] [2,2,2,2,2,1,1,1,1,1,1] = (-40 : ℤ) := by
  decide +kernel

theorem fact4x200960x260778 : directEndpoint [9,4,4,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-64 : ℤ) := by
  refine certified_endpoint [([7,4,4,1],-60),([9,3,3,1],-36),([9,4,2,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x50240x65194,fact4x51456x65194,fact4x53504x65194,by simp⟩

theorem fact4x214016x260778 : directEndpoint [11,4,2,1] [2,2,2,2,2,2,1,1,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([9,4,2,1],-40),([11,2,2,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x53504x65194,fact4x54272x65194,by simp⟩

theorem fact4x803840x1043114 : directEndpoint [11,4,4,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (16 : ℤ) := by
  refine certified_endpoint [([9,4,4,1],-64),([11,3,3,1],-120),([11,4,2,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x200960x260778,fact4x205824x260778,fact4x214016x260778,by simp⟩

theorem fact4x856064x1043114 : directEndpoint [13,4,2,1] [2,2,2,2,2,2,2,1,1,1,1,1,1] = (-25 : ℤ) := by
  refine certified_endpoint [([11,4,2,1],-40),([13,2,2,1],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x214016x260778,fact4x217088x260778,by simp⟩

theorem fact4x3215360x4172458 : directEndpoint [13,4,4,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (255 : ℤ) := by
  refine certified_endpoint [([11,4,4,1],16),([13,3,3,1],-264),([13,4,2,1],-25)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x803840x1043114,fact4x823296x1043114,fact4x856064x1043114,by simp⟩

theorem fact4x3424256x4172458 : directEndpoint [15,4,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (10 : ℤ) := by
  refine certified_endpoint [([13,4,2,1],-25),([15,2,2,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x856064x1043114,fact4x868352x1043114,by simp⟩

theorem fact4x12861440x16689834 : directEndpoint [15,4,4,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (748 : ℤ) := by
  refine certified_endpoint [([13,4,4,1],255),([15,3,3,1],-483),([15,4,2,1],10)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3215360x4172458,fact4x3293184x4172458,fact4x3424256x4172458,by simp⟩

theorem fact4x13697024x16689834 : directEndpoint [17,4,2,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (70 : ℤ) := by
  refine certified_endpoint [([15,4,2,1],10),([17,2,2,1],60)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3424256x4172458,fact4x3473408x4172458,by simp⟩

theorem fact4x51445760x66759338 : directEndpoint [17,4,4,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1] = (1610 : ℤ) := by
  refine certified_endpoint [([15,4,4,1],748),([17,3,3,1],-792),([17,4,2,1],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x12861440x16689834,fact4x13172736x16689834,fact4x13697024x16689834,by simp⟩

theorem fact4x12560x15018 : directEndpoint [5,4,4,1] [2,2,2,2,2,2,1,1] = (25 : ℤ) := by
  decide +kernel

theorem fact4x13376x15018 : directEndpoint [7,4,2,1] [2,2,2,2,2,2,1,1] = (14 : ℤ) := by
  decide +kernel

theorem fact4x50240x60074 : directEndpoint [7,4,4,1] [2,2,2,2,2,2,2,1,1] = (84 : ℤ) := by
  refine certified_endpoint [([5,4,4,1],25),([7,3,3,1],-45),([7,4,2,1],14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x12560x15018,fact4x12864x15018,fact4x13376x15018,by simp⟩

theorem fact4x53504x60074 : directEndpoint [9,4,2,1] [2,2,2,2,2,2,2,1,1] = (28 : ℤ) := by
  decide +kernel

theorem fact4x200960x240298 : directEndpoint [9,4,4,1] [2,2,2,2,2,2,2,2,1,1] = (196 : ℤ) := by
  refine certified_endpoint [([7,4,4,1],84),([9,3,3,1],-84),([9,4,2,1],28)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x50240x60074,fact4x51456x60074,fact4x53504x60074,by simp⟩

theorem fact4x214016x240298 : directEndpoint [11,4,2,1] [2,2,2,2,2,2,2,2,1,1] = (48 : ℤ) := by
  refine certified_endpoint [([9,4,2,1],28),([11,2,2,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x53504x60074,fact4x54272x60074,by simp⟩

theorem fact4x803840x961194 : directEndpoint [11,4,4,1] [2,2,2,2,2,2,2,2,2,1,1] = (384 : ℤ) := by
  refine certified_endpoint [([9,4,4,1],196),([11,3,3,1],-140),([11,4,2,1],48)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x200960x240298,fact4x205824x240298,fact4x214016x240298,by simp⟩

theorem fact4x856064x961194 : directEndpoint [13,4,2,1] [2,2,2,2,2,2,2,2,2,1,1] = (75 : ℤ) := by
  refine certified_endpoint [([11,4,2,1],48),([13,2,2,1],27)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x214016x240298,fact4x217088x240298,by simp⟩

theorem fact4x3215360x3844778 : directEndpoint [13,4,4,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (675 : ℤ) := by
  refine certified_endpoint [([11,4,4,1],384),([13,3,3,1],-216),([13,4,2,1],75)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x803840x961194,fact4x823296x961194,fact4x856064x961194,by simp⟩

theorem fact4x3424256x3844778 : directEndpoint [15,4,2,1] [2,2,2,2,2,2,2,2,2,2,1,1] = (110 : ℤ) := by
  refine certified_endpoint [([13,4,2,1],75),([15,2,2,1],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x856064x961194,fact4x868352x961194,by simp⟩

theorem fact4x12861440x15379114 : directEndpoint [15,4,4,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (1100 : ℤ) := by
  refine certified_endpoint [([13,4,4,1],675),([15,3,3,1],-315),([15,4,2,1],110)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3215360x3844778,fact4x3293184x3844778,fact4x3424256x3844778,by simp⟩

theorem fact4x13697024x15379114 : directEndpoint [17,4,2,1] [2,2,2,2,2,2,2,2,2,2,2,1,1] = (154 : ℤ) := by
  refine certified_endpoint [([15,4,2,1],110),([17,2,2,1],44)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x3424256x3844778,fact4x3473408x3844778,by simp⟩

theorem fact4x51445760x61516458 : directEndpoint [17,4,4,1] [2,2,2,2,2,2,2,2,2,2,2,2,1,1] = (1694 : ℤ) := by
  refine certified_endpoint [([15,4,4,1],1100),([17,3,3,1],-440),([17,4,2,1],154)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x12861440x15379114,fact4x13172736x15379114,fact4x13697024x15379114,by simp⟩

private theorem ready41 : reuseEndpoint [(([17,4,4,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1,1]),3234),(([17,4,4,1],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1]),1610),(([17,4,4,1],[2,2,2,2,2,2,2,2,2,2,2,2,1,1]),1694)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x51445760x65710762,fact4x51445760x66759338,fact4x51445760x61516458,by simp⟩
def rows32 : List (List ℕ) := [[4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src32 : rows32.all sourceCheck = true := by decide +kernel
theorem norm32 : (rows32.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos32 : (rows32.map (finiteEnergyTerm 26 X true)).sum = (3507695216846970589440000000 : ℤ) := by decide +kernel
theorem neg32 : (rows32.map (finiteEnergyTerm 26 X false)).sum = (3507695216846970589440000000 : ℤ) := by decide +kernel
theorem trg32 : rows32.all targetCheck = true := by decide +kernel

def rows33 : List (List ℕ) := [[4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src33 : rows33.all sourceCheck = true := by decide +kernel
theorem norm33 : (rows33.map (sourceTerm 26 X)).sum = (225159288232919040000000 : ℤ) := by decide +kernel
theorem pos33 : (rows33.map (finiteEnergyTerm 26 X true)).sum = (504387599712806884676871709440000000 : ℤ) := by decide +kernel
theorem neg33 : (rows33.map (finiteEnergyTerm 26 X false)).sum = (505589855204687322765469213440000000 : ℤ) := by decide +kernel
theorem trg33 : rows33.all targetCheck = true := by decide +kernel

def rows34 : List (List ℕ) := [[4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src34 : rows34.all sourceCheck = true := by
  simp only [rows34,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass67103400⟩
theorem norm34 : (rows34.map (sourceTerm 26 X)).sum = (39604941468662169600000 : ℤ) := by decide +kernel
theorem pos34 : (rows34.map (finiteEnergyTerm 26 X true)).sum = (25921158153501736168243200000000 : ℤ) := by decide +kernel
theorem neg34 : (rows34.map (finiteEnergyTerm 26 X false)).sum = (237394816468881358931804160000000 : ℤ) := by decide +kernel
theorem trg34 : rows34.all targetCheck = true := by decide +kernel

def rows35 : List (List ℕ) := [[4,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[4,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1],[4,2,2,2,2,2,2,2,2,1,1,1,1,1,1],[4,2,2,2,2,2,2,2,2,2,1,1,1,1],[4,2,2,2,2,2,2,2,2,2,2,1,1]]
theorem src35 : rows35.all sourceCheck = true := by
  simp only [rows35,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass67021480,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm35 : (rows35.map (sourceTerm 26 X)).sum = (311181682968059904000000 : ℤ) := by decide +kernel
theorem pos35 : (rows35.map (finiteEnergyTerm 26 X true)).sum = (95815976126034232242245111040000000 : ℤ) := by decide +kernel
theorem neg35 : (rows35.map (finiteEnergyTerm 26 X false)).sum = (97477554869940786421101661440000000 : ℤ) := by decide +kernel
theorem trg35 : rows35.all targetCheck = true := by
  unfold targetCheck
  rw [←ready35]
  decide +kernel

def rows36 : List (List ℕ) := [[4,2,2,2,2,2,2,2,2,2,2,2]]
theorem src36 : rows36.all sourceCheck = true := by decide +kernel
theorem norm36 : (rows36.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos36 : (rows36.map (finiteEnergyTerm 26 X true)).sum = (2197693822687216718254790400000000 : ℤ) := by decide +kernel
theorem neg36 : (rows36.map (finiteEnergyTerm 26 X false)).sum = (2197693822687216718254790400000000 : ℤ) := by decide +kernel
theorem trg36 : rows36.all targetCheck = true := by
  unfold targetCheck
  rw [←ready36]
  decide +kernel

def rows37 : List (List ℕ) := [[4,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src37 : rows37.all sourceCheck = true := by decide +kernel
theorem norm37 : (rows37.map (sourceTerm 26 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos37 : (rows37.map (finiteEnergyTerm 26 X true)).sum = (302578610804870400000 : ℤ) := by decide +kernel
theorem neg37 : (rows37.map (finiteEnergyTerm 26 X false)).sum = (302578610804870400000 : ℤ) := by decide +kernel
theorem trg37 : rows37.all targetCheck = true := by decide +kernel

def rows38 : List (List ℕ) := [[4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src38 : rows38.all sourceCheck = true := by decide +kernel
theorem norm38 : (rows38.map (sourceTerm 26 X)).sum = (478463487494952960000000 : ℤ) := by decide +kernel
theorem pos38 : (rows38.map (finiteEnergyTerm 26 X true)).sum = (4845719192123607120120593834438400000 : ℤ) := by decide +kernel
theorem neg38 : (rows38.map (finiteEnergyTerm 26 X false)).sum = (4845721195010042852993280631238400000 : ℤ) := by decide +kernel
theorem trg38 : rows38.all targetCheck = true := by decide +kernel

def rows39 : List (List ℕ) := [[4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,2,1,1,1,1,1,1,1,1,1],[4,3,2,2,2,2,2,2,1,1,1,1,1,1,1]]
theorem src39 : rows39.all sourceCheck = true := by
  simp only [rows39,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,pass67065160,by decide +kernel⟩
theorem norm39 : (rows39.map (sourceTerm 26 X)).sum = (738965567336586670080000 : ℤ) := by decide +kernel
theorem pos39 : (rows39.map (finiteEnergyTerm 26 X true)).sum = (56823304695365874941034439680000 : ℤ) := by decide +kernel
theorem neg39 : (rows39.map (finiteEnergyTerm 26 X false)).sum = (59916673677482213668922926080000 : ℤ) := by decide +kernel
theorem trg39 : rows39.all targetCheck = true := by decide +kernel

def rows40 : List (List ℕ) := [[4,3,2,2,2,2,2,2,2,1,1,1,1,1],[4,3,2,2,2,2,2,2,2,2,1,1,1],[4,3,2,2,2,2,2,2,2,2,2,1],[4,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src40 : rows40.all sourceCheck = true := by
  simp only [rows40,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨pass66409800,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem norm40 : (rows40.map (sourceTerm 26 X)).sum = (196562855853362718720000 : ℤ) := by decide +kernel
theorem pos40 : (rows40.map (finiteEnergyTerm 26 X true)).sum = (115006086477380515848677326080000 : ℤ) := by decide +kernel
theorem neg40 : (rows40.map (finiteEnergyTerm 26 X false)).sum = (114892729195780701626556775680000 : ℤ) := by decide +kernel
theorem trg40 : rows40.all targetCheck = true := by
  unfold targetCheck
  rw [←ready40]
  decide +kernel

def rows41 : List (List ℕ) := [[4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,2,1,1,1,1,1,1,1,1,1,1],[4,3,3,2,2,2,2,1,1,1,1,1,1,1,1],[4,3,3,2,2,2,2,2,1,1,1,1,1,1],[4,3,3,2,2,2,2,2,2,1,1,1,1],[4,3,3,2,2,2,2,2,2,2,1,1],[4,3,3,2,2,2,2,2,2,2,2],[4,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,3,2,1,1,1,1,1,1,1,1,1,1,1],[4,3,3,3,2,2,1,1,1,1,1,1,1,1,1],[4,3,3,3,2,2,2,1,1,1,1,1,1,1],[4,3,3,3,2,2,2,2,1,1,1,1,1],[4,3,3,3,2,2,2,2,2,1,1,1]]
theorem src41 : rows41.all sourceCheck = true := by
  simp only [rows41,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨by decide +kernel,pass67086920,by decide +kernel,pass66759240,by decide +kernel,pass61516360,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,pass66933320,by decide +kernel,pass64311880⟩
theorem norm41 : (rows41.map (sourceTerm 26 X)).sum = (2554774113736196352000000 : ℤ) := by decide +kernel
theorem pos41 : (rows41.map (finiteEnergyTerm 26 X true)).sum = (205739594277273835743063939840000 : ℤ) := by decide +kernel
theorem neg41 : (rows41.map (finiteEnergyTerm 26 X false)).sum = (194704488022217047437090528000000 : ℤ) := by decide +kernel
theorem trg41 : rows41.all targetCheck = true := by
  unfold targetCheck
  rw [←ready41]
  decide +kernel


#print axioms trg41
end
end KiwiLean.S0047.FiniteAtlas26
