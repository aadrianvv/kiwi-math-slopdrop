import KiwiLean.S0047.FiniteEndpointFacts
import KiwiLean.S0047.FiniteAtlas25Data
namespace KiwiLean.S0047.FiniteAtlas25
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000


theorem fact4x6824x8106 : directEndpoint [4,2,2,2,2,1] [2,2,2,2,1,1,1,1,1] = (-24 : ℤ) := by
  decide +kernel

theorem fact4x7840x8106 : directEndpoint [6,2,2,1,1,1] [2,2,2,2,1,1,1,1,1] = (16 : ℤ) := by
  decide +kernel

theorem fact4x27296x32426 : directEndpoint [6,2,2,2,2,1] [2,2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,1],-24),([6,2,2,1,1,1],16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x6824x8106,fact4x7840x8106,by simp⟩

theorem fact4x8064x8106 : directEndpoint [8,1,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem fact4x6784x8106 : directEndpoint [8,2,2,1] [2,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem fact4x31360x32426 : directEndpoint [8,2,2,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([6,2,2,1,1,1],16),([8,1,1,1,1,1],8),([8,2,2,1],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x7840x8106,fact4x8064x8106,fact4x6784x8106,by simp⟩

theorem fact4x109184x129706 : directEndpoint [8,2,2,2,2,1] [2,2,2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,1],-40),([8,2,2,1,1,1],0)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x27296x32426,fact4x31360x32426,by simp⟩

theorem fact4x32256x32426 : directEndpoint [10,1,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact4x27136x32426 : directEndpoint [10,2,2,1] [2,2,2,2,2,1,1,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact4x125440x129706 : directEndpoint [10,2,2,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  refine certified_endpoint [([8,2,2,1,1,1],0),([10,1,1,1,1,1],20),([10,2,2,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x31360x32426,fact4x32256x32426,fact4x27136x32426,by simp⟩

theorem fact4x436736x518826 : directEndpoint [10,2,2,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (0 : ℤ) := by
  refine certified_endpoint [([8,2,2,2,2,1],-40),([10,2,2,1,1,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x109184x129706,fact4x125440x129706,by simp⟩

theorem fact4x30720x32426 : directEndpoint [12,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-16 : ℤ) := by
  decide +kernel

theorem fact4x129024x129706 : directEndpoint [12,1,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([10,1,1,1,1,1],20),([12,1,1,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x32256x32426,fact4x30720x32426,by simp⟩

theorem fact4x108544x129706 : directEndpoint [12,2,2,1] [2,2,2,2,2,2,1,1,1,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact4x501760x518826 : directEndpoint [12,2,2,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-112 : ℤ) := by
  refine certified_endpoint [([10,2,2,1,1,1],-40),([12,1,1,1,1,1],36),([12,2,2,1],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x125440x129706,fact4x129024x129706,fact4x108544x129706,by simp⟩

theorem fact4x1746944x2075306 : directEndpoint [12,2,2,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (112 : ℤ) := by
  refine certified_endpoint [([10,2,2,2,2,1],0),([12,2,2,1,1,1],-112)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x436736x518826,fact4x501760x518826,by simp⟩

theorem fact4x122880x129706 : directEndpoint [14,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact4x516096x518826 : directEndpoint [14,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([12,1,1,1,1,1],36),([14,1,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x129024x129706,fact4x122880x129706,by simp⟩

theorem fact4x434176x518826 : directEndpoint [14,2,2,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([12,2,2,1],36),([14,1,1,1],-20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x108544x129706,fact4x122880x129706,by simp⟩

theorem fact4x2007040x2075306 : directEndpoint [14,2,2,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-224 : ℤ) := by
  refine certified_endpoint [([12,2,2,1,1,1],-112),([14,1,1,1,1,1],56),([14,2,2,1],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x501760x518826,fact4x516096x518826,fact4x434176x518826,by simp⟩

theorem fact4x6987776x8301226 : directEndpoint [14,2,2,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (336 : ℤ) := by
  refine certified_endpoint [([12,2,2,2,2,1],112),([14,2,2,1,1,1],-224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x1746944x2075306,fact4x2007040x2075306,by simp⟩

theorem fact4x491520x518826 : directEndpoint [16,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-24 : ℤ) := by
  decide +kernel

theorem fact4x2064384x2075306 : directEndpoint [16,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([14,1,1,1,1,1],56),([16,1,1,1],-24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x516096x518826,fact4x491520x518826,by simp⟩

theorem fact4x1736704x2075306 : directEndpoint [16,2,2,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (80 : ℤ) := by
  refine certified_endpoint [([14,2,2,1],56),([16,1,1,1],-24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x434176x518826,fact4x491520x518826,by simp⟩

theorem fact4x8028160x8301226 : directEndpoint [16,2,2,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (-384 : ℤ) := by
  refine certified_endpoint [([14,2,2,1,1,1],-224),([16,1,1,1,1,1],80),([16,2,2,1],80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2007040x2075306,fact4x2064384x2075306,fact4x1736704x2075306,by simp⟩

theorem fact4x27951104x33204906 : directEndpoint [16,2,2,2,2,1] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (720 : ℤ) := by
  refine certified_endpoint [([14,2,2,2,2,1],336),([16,2,2,1,1,1],-384)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x6987776x8301226,fact4x8028160x8301226,by simp⟩

theorem fact4x6824x7850 : directEndpoint [4,2,2,2,2,1] [2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact4x7840x7850 : directEndpoint [6,2,2,1,1,1] [2,2,2,2,2,1,1,1] = (-40 : ℤ) := by
  decide +kernel

theorem fact4x27296x31402 : directEndpoint [6,2,2,2,2,1] [2,2,2,2,2,2,1,1,1] = (60 : ℤ) := by
  refine certified_endpoint [([4,2,2,2,2,1],20),([6,2,2,1,1,1],-40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x6824x7850,fact4x7840x7850,by simp⟩

theorem fact4x8064x7850 : directEndpoint [8,1,1,1,1,1] [2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact4x6784x7850 : directEndpoint [8,2,2,1] [2,2,2,2,2,1,1,1] = (20 : ℤ) := by
  decide +kernel

theorem fact4x31360x31402 : directEndpoint [8,2,2,1,1,1] [2,2,2,2,2,2,1,1,1] = (-80 : ℤ) := by
  refine certified_endpoint [([6,2,2,1,1,1],-40),([8,1,1,1,1,1],20),([8,2,2,1],20)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x7840x7850,fact4x8064x7850,fact4x6784x7850,by simp⟩

theorem fact4x109184x125610 : directEndpoint [8,2,2,2,2,1] [2,2,2,2,2,2,2,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([6,2,2,2,2,1],60),([8,2,2,1,1,1],-80)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x27296x31402,fact4x31360x31402,by simp⟩

theorem fact4x32256x31402 : directEndpoint [10,1,1,1,1,1] [2,2,2,2,2,2,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem fact4x27136x31402 : directEndpoint [10,2,2,1] [2,2,2,2,2,2,1,1,1] = (30 : ℤ) := by
  decide +kernel

theorem fact4x125440x125610 : directEndpoint [10,2,2,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (-140 : ℤ) := by
  refine certified_endpoint [([8,2,2,1,1,1],-80),([10,1,1,1,1,1],30),([10,2,2,1],30)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x31360x31402,fact4x32256x31402,fact4x27136x31402,by simp⟩

theorem fact4x436736x502442 : directEndpoint [10,2,2,2,2,1] [2,2,2,2,2,2,2,2,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([8,2,2,2,2,1],140),([10,2,2,1,1,1],-140)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x109184x125610,fact4x125440x125610,by simp⟩

theorem fact4x30720x31402 : directEndpoint [12,1,1,1] [2,2,2,2,2,2,1,1,1] = (-12 : ℤ) := by
  decide +kernel

theorem fact4x129024x125610 : directEndpoint [12,1,1,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (42 : ℤ) := by
  refine certified_endpoint [([10,1,1,1,1,1],30),([12,1,1,1],-12)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x32256x31402,fact4x30720x31402,by simp⟩

theorem fact4x108544x125610 : directEndpoint [12,2,2,1] [2,2,2,2,2,2,2,1,1,1] = (42 : ℤ) := by
  decide +kernel

theorem fact4x501760x502442 : directEndpoint [12,2,2,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-224 : ℤ) := by
  refine certified_endpoint [([10,2,2,1,1,1],-140),([12,1,1,1,1,1],42),([12,2,2,1],42)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x125440x125610,fact4x129024x125610,fact4x108544x125610,by simp⟩

theorem fact4x1746944x2009770 : directEndpoint [12,2,2,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (504 : ℤ) := by
  refine certified_endpoint [([10,2,2,2,2,1],280),([12,2,2,1,1,1],-224)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x436736x502442,fact4x501760x502442,by simp⟩

theorem fact4x122880x125610 : directEndpoint [14,1,1,1] [2,2,2,2,2,2,2,1,1,1] = (-14 : ℤ) := by
  decide +kernel

theorem fact4x516096x502442 : directEndpoint [14,1,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([12,1,1,1,1,1],42),([14,1,1,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x129024x125610,fact4x122880x125610,by simp⟩

theorem fact4x434176x502442 : directEndpoint [14,2,2,1] [2,2,2,2,2,2,2,2,1,1,1] = (56 : ℤ) := by
  refine certified_endpoint [([12,2,2,1],42),([14,1,1,1],-14)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x108544x125610,fact4x122880x125610,by simp⟩

theorem fact4x2007040x2009770 : directEndpoint [14,2,2,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (-336 : ℤ) := by
  refine certified_endpoint [([12,2,2,1,1,1],-224),([14,1,1,1,1,1],56),([14,2,2,1],56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x501760x502442,fact4x516096x502442,fact4x434176x502442,by simp⟩

theorem fact4x6987776x8039082 : directEndpoint [14,2,2,2,2,1] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (840 : ℤ) := by
  refine certified_endpoint [([12,2,2,2,2,1],504),([14,2,2,1,1,1],-336)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x1746944x2009770,fact4x2007040x2009770,by simp⟩

theorem fact4x491520x502442 : directEndpoint [16,1,1,1] [2,2,2,2,2,2,2,2,1,1,1] = (-16 : ℤ) := by
  decide +kernel

theorem fact4x2064384x2009770 : directEndpoint [16,1,1,1,1,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (72 : ℤ) := by
  refine certified_endpoint [([14,1,1,1,1,1],56),([16,1,1,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x516096x502442,fact4x491520x502442,by simp⟩

theorem fact4x1736704x2009770 : directEndpoint [16,2,2,1] [2,2,2,2,2,2,2,2,2,1,1,1] = (72 : ℤ) := by
  refine certified_endpoint [([14,2,2,1],56),([16,1,1,1],-16)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x434176x502442,fact4x491520x502442,by simp⟩

theorem fact4x8028160x8039082 : directEndpoint [16,2,2,1,1,1] [2,2,2,2,2,2,2,2,2,2,1,1,1] = (-480 : ℤ) := by
  refine certified_endpoint [([14,2,2,1,1,1],-336),([16,1,1,1,1,1],72),([16,2,2,1],72)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x2007040x2009770,fact4x2064384x2009770,fact4x1736704x2009770,by simp⟩

theorem fact4x27951104x32156330 : directEndpoint [16,2,2,2,2,1] [2,2,2,2,2,2,2,2,2,2,2,1,1,1] = (1320 : ℤ) := by
  refine certified_endpoint [([14,2,2,2,2,1],840),([16,2,2,1,1,1],-480)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x6987776x8039082,fact4x8028160x8039082,by simp⟩

private theorem ready41 : reuseEndpoint [(([16,2,2,2,2,1],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1]),720),(([16,2,2,2,2,1],[2,2,2,2,2,2,2,2,2,2,2,1,1,1]),1320)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x27951104x33204906,fact4x27951104x32156330,by simp⟩

theorem fact4x5460x8106 : directEndpoint [3,2,2,2,2,2] [2,2,2,2,1,1,1,1,1] = (7 : ℤ) := by
  decide +kernel

theorem fact4x7504x8106 : directEndpoint [5,2,2,2,1,1] [2,2,2,2,1,1,1,1,1] = (-40 : ℤ) := by
  decide +kernel

theorem fact4x5456x8106 : directEndpoint [5,2,2,2,2] [2,2,2,2,1,1,1,1,1] = (-3 : ℤ) := by
  decide +kernel

theorem fact4x21840x32426 : directEndpoint [5,2,2,2,2,2] [2,2,2,2,2,1,1,1,1,1] = (44 : ℤ) := by
  refine certified_endpoint [([3,2,2,2,2,2],7),([5,2,2,2,1,1],-40),([5,2,2,2,2],-3)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x5460x8106,fact4x7504x8106,fact4x5456x8106,by simp⟩

theorem fact4x8000x8106 : directEndpoint [7,2,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (34 : ℤ) := by
  decide +kernel

theorem fact4x5440x8106 : directEndpoint [7,2,2,2] [2,2,2,2,1,1,1,1,1] = (36 : ℤ) := by
  decide +kernel

theorem fact4x30016x32426 : directEndpoint [7,2,2,2,1,1] [2,2,2,2,2,1,1,1,1,1] = (-110 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,1,1],-40),([7,2,1,1,1,1],34),([7,2,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x7504x8106,fact4x8000x8106,fact4x5440x8106,by simp⟩

theorem fact4x7488x8106 : directEndpoint [7,2,2,1,1] [2,2,2,2,1,1,1,1,1] = (27 : ℤ) := by
  decide +kernel

theorem fact4x21824x32426 : directEndpoint [7,2,2,2,2] [2,2,2,2,2,1,1,1,1,1] = (6 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2],-3),([7,2,2,1,1],27),([7,2,2,2],36)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x5456x8106,fact4x7488x8106,fact4x5440x8106,by simp⟩

theorem fact4x87360x129706 : directEndpoint [7,2,2,2,2,2] [2,2,2,2,2,2,1,1,1,1,1] = (160 : ℤ) := by
  refine certified_endpoint [([5,2,2,2,2,2],44),([7,2,2,2,1,1],-110),([7,2,2,2,2],6)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x21840x32426,fact4x30016x32426,fact4x21824x32426,by simp⟩

theorem fact4x32000x32426 : directEndpoint [9,2,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (60 : ℤ) := by
  decide +kernel

theorem fact4x21760x32426 : directEndpoint [9,2,2,2] [2,2,2,2,2,1,1,1,1,1] = (70 : ℤ) := by
  decide +kernel

theorem fact4x120064x129706 : directEndpoint [9,2,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-240 : ℤ) := by
  refine certified_endpoint [([7,2,2,2,1,1],-110),([9,2,1,1,1,1],60),([9,2,2,2],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x30016x32426,fact4x32000x32426,fact4x21760x32426,by simp⟩

theorem fact4x7936x8106 : directEndpoint [9,1,1,1,1] [2,2,2,2,1,1,1,1,1] = (-17 : ℤ) := by
  decide +kernel

theorem fact4x5376x8106 : directEndpoint [9,2,2] [2,2,2,2,1,1,1,1,1] = (8 : ℤ) := by
  decide +kernel

theorem fact4x29952x32426 : directEndpoint [9,2,2,1,1] [2,2,2,2,2,1,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([7,2,2,1,1],27),([9,1,1,1,1],-17),([9,2,2],8)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x7488x8106,fact4x7936x8106,fact4x5376x8106,by simp⟩

theorem fact4x87296x129706 : directEndpoint [9,2,2,2,2] [2,2,2,2,2,2,1,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([7,2,2,2,2],6),([9,2,2,1,1],36),([9,2,2,2],70)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x21824x32426,fact4x29952x32426,fact4x21760x32426,by simp⟩

theorem fact4x349440x518826 : directEndpoint [9,2,2,2,2,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (440 : ℤ) := by
  refine certified_endpoint [([7,2,2,2,2,2],160),([9,2,2,2,1,1],-240),([9,2,2,2,2],40)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x87360x129706,fact4x120064x129706,fact4x87296x129706,by simp⟩

theorem fact4x29696x32426 : directEndpoint [11,2,1,1] [2,2,2,2,2,1,1,1,1,1] = (-35 : ℤ) := by
  decide +kernel

theorem fact4x128000x129706 : directEndpoint [11,2,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (95 : ℤ) := by
  refine certified_endpoint [([9,2,1,1,1,1],60),([11,2,1,1],-35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x32000x32426,fact4x29696x32426,by simp⟩

theorem fact4x21504x32426 : directEndpoint [11,2,2] [2,2,2,2,2,1,1,1,1,1] = (15 : ℤ) := by
  decide +kernel

theorem fact4x87040x129706 : directEndpoint [11,2,2,2] [2,2,2,2,2,2,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([9,2,2,2],70),([11,2,1,1],-35),([11,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x21760x32426,fact4x29696x32426,fact4x21504x32426,by simp⟩

theorem fact4x480256x518826 : directEndpoint [11,2,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-455 : ℤ) := by
  refine certified_endpoint [([9,2,2,2,1,1],-240),([11,2,1,1,1,1],95),([11,2,2,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x120064x129706,fact4x128000x129706,fact4x87040x129706,by simp⟩

theorem fact4x31744x32426 : directEndpoint [11,1,1,1,1] [2,2,2,2,2,1,1,1,1,1] = (-19 : ℤ) := by
  decide +kernel

theorem fact4x119808x129706 : directEndpoint [11,2,2,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (40 : ℤ) := by
  refine certified_endpoint [([9,2,2,1,1],36),([11,1,1,1,1],-19),([11,2,2],15)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x29952x32426,fact4x31744x32426,fact4x21504x32426,by simp⟩

theorem fact4x349184x518826 : directEndpoint [11,2,2,2,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (120 : ℤ) := by
  refine certified_endpoint [([9,2,2,2,2],40),([11,2,2,1,1],40),([11,2,2,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x87296x129706,fact4x119808x129706,fact4x87040x129706,by simp⟩

theorem fact4x1397760x2075306 : directEndpoint [11,2,2,2,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (1015 : ℤ) := by
  refine certified_endpoint [([9,2,2,2,2,2],440),([11,2,2,2,1,1],-455),([11,2,2,2,2],120)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x349440x518826,fact4x480256x518826,fact4x349184x518826,by simp⟩

theorem fact4x118784x129706 : directEndpoint [13,2,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-45 : ℤ) := by
  decide +kernel

theorem fact4x512000x518826 : directEndpoint [13,2,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (140 : ℤ) := by
  refine certified_endpoint [([11,2,1,1,1,1],95),([13,2,1,1],-45)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x128000x129706,fact4x118784x129706,by simp⟩

theorem fact4x86016x129706 : directEndpoint [13,2,2] [2,2,2,2,2,2,1,1,1,1,1] = (24 : ℤ) := by
  decide +kernel

theorem fact4x348160x518826 : directEndpoint [13,2,2,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (189 : ℤ) := by
  refine certified_endpoint [([11,2,2,2],120),([13,2,1,1],-45),([13,2,2],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x87040x129706,fact4x118784x129706,fact4x86016x129706,by simp⟩

theorem fact4x1921024x2075306 : directEndpoint [13,2,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (-784 : ℤ) := by
  refine certified_endpoint [([11,2,2,2,1,1],-455),([13,2,1,1,1,1],140),([13,2,2,2],189)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x480256x518826,fact4x512000x518826,fact4x348160x518826,by simp⟩

theorem fact4x126976x129706 : directEndpoint [13,1,1,1,1] [2,2,2,2,2,2,1,1,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact4x479232x518826 : directEndpoint [13,2,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (36 : ℤ) := by
  refine certified_endpoint [([11,2,2,1,1],40),([13,1,1,1,1],-20),([13,2,2],24)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x119808x129706,fact4x126976x129706,fact4x86016x129706,by simp⟩

theorem fact4x1396736x2075306 : directEndpoint [13,2,2,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (273 : ℤ) := by
  refine certified_endpoint [([11,2,2,2,2],120),([13,2,2,1,1],36),([13,2,2,2],189)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x349184x518826,fact4x479232x518826,fact4x348160x518826,by simp⟩

theorem fact4x5591040x8301226 : directEndpoint [13,2,2,2,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (2072 : ℤ) := by
  refine certified_endpoint [([11,2,2,2,2,2],1015),([13,2,2,2,1,1],-784),([13,2,2,2,2],273)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x1397760x2075306,fact4x1921024x2075306,fact4x1396736x2075306,by simp⟩

theorem fact4x475136x518826 : directEndpoint [15,2,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-56 : ℤ) := by
  decide +kernel

theorem fact4x2048000x2075306 : directEndpoint [15,2,1,1,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (196 : ℤ) := by
  refine certified_endpoint [([13,2,1,1,1,1],140),([15,2,1,1],-56)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x512000x518826,fact4x475136x518826,by simp⟩

theorem fact4x344064x518826 : directEndpoint [15,2,2] [2,2,2,2,2,2,2,1,1,1,1,1] = (35 : ℤ) := by
  decide +kernel

theorem fact4x1392640x2075306 : directEndpoint [15,2,2,2] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (280 : ℤ) := by
  refine certified_endpoint [([13,2,2,2],189),([15,2,1,1],-56),([15,2,2],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x348160x518826,fact4x475136x518826,fact4x344064x518826,by simp⟩

theorem fact4x7684096x8301226 : directEndpoint [15,2,2,2,1,1] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (-1260 : ℤ) := by
  refine certified_endpoint [([13,2,2,2,1,1],-784),([15,2,1,1,1,1],196),([15,2,2,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x1921024x2075306,fact4x2048000x2075306,fact4x1392640x2075306,by simp⟩

theorem fact4x507904x518826 : directEndpoint [15,1,1,1,1] [2,2,2,2,2,2,2,1,1,1,1,1] = (-20 : ℤ) := by
  decide +kernel

theorem fact4x1916928x2075306 : directEndpoint [15,2,2,1,1] [2,2,2,2,2,2,2,2,1,1,1,1,1] = (21 : ℤ) := by
  refine certified_endpoint [([13,2,2,1,1],36),([15,1,1,1,1],-20),([15,2,2],35)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x479232x518826,fact4x507904x518826,fact4x344064x518826,by simp⟩

theorem fact4x5586944x8301226 : directEndpoint [15,2,2,2,2] [2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (532 : ℤ) := by
  refine certified_endpoint [([13,2,2,2,2],273),([15,2,2,1,1],21),([15,2,2,2],280)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x1396736x2075306,fact4x1916928x2075306,fact4x1392640x2075306,by simp⟩

theorem fact4x22364160x33204906 : directEndpoint [15,2,2,2,2,2] [2,2,2,2,2,2,2,2,2,2,1,1,1,1,1] = (3864 : ℤ) := by
  refine certified_endpoint [([13,2,2,2,2,2],2072),([15,2,2,2,1,1],-1260),([15,2,2,2,2],532)] (by decide) (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x5591040x8301226,fact4x7684096x8301226,fact4x5586944x8301226,by simp⟩

private theorem ready45 : reuseEndpoint [(([15,2,2,2,2,2],[2,2,2,2,2,2,2,2,2,2,1,1,1,1,1]),3864)] = directEndpoint := by
  refine reuse_endpoint_eq _ ?_
  simp only [List.forall_mem_cons]
  exact ⟨fact4x22364160x33204906,by simp⟩
def rows40 : List (List ℕ) := [[6,4,4,3,2,2,2,2],[6,4,4,3,3,1,1,1,1,1],[6,4,4,3,3,2,1,1,1],[6,4,4,3,3,2,2,1],[6,4,4,3,3,3,1,1],[6,4,4,3,3,3,2],[6,4,4,4,1,1,1,1,1,1,1],[6,4,4,4,2,1,1,1,1,1],[6,4,4,4,2,2,1,1,1],[6,4,4,4,2,2,2,1],[6,4,4,4,3,1,1,1,1],[6,4,4,4,3,2,1,1],[6,4,4,4,3,2,2],[6,4,4,4,3,3,1],[6,4,4,4,4,1,1,1],[6,4,4,4,4,2,1]]
theorem src40 : rows40.all sourceCheck = true := by decide +kernel
theorem norm40 : (rows40.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos40 : (rows40.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg40 : (rows40.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg40 : rows40.all targetCheck = true := by decide +kernel

def rows41 : List (List ℕ) := [[6,4,4,4,4,3],[6,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,5,2,1,1,1,1,1,1,1,1,1,1,1,1],[6,5,2,2,1,1,1,1,1,1,1,1,1,1],[6,5,2,2,2,1,1,1,1,1,1,1,1],[6,5,2,2,2,2,1,1,1,1,1,1],[6,5,2,2,2,2,2,1,1,1,1],[6,5,2,2,2,2,2,2,1,1],[6,5,2,2,2,2,2,2,2],[6,5,3,1,1,1,1,1,1,1,1,1,1,1],[6,5,3,2,1,1,1,1,1,1,1,1,1],[6,5,3,2,2,1,1,1,1,1,1,1],[6,5,3,2,2,2,1,1,1,1,1],[6,5,3,2,2,2,2,1,1,1],[6,5,3,2,2,2,2,2,1],[6,5,3,3,1,1,1,1,1,1,1,1]]
theorem src41 : rows41.all sourceCheck = true := by decide +kernel
theorem norm41 : (rows41.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos41 : (rows41.map (finiteEnergyTerm 25 X true)).sum = (1447344090788964610225471488000 : ℤ) := by decide +kernel
theorem neg41 : (rows41.map (finiteEnergyTerm 25 X false)).sum = (1447344090788964610225471488000 : ℤ) := by decide +kernel
theorem trg41 : rows41.all targetCheck = true := by
  unfold targetCheck
  rw [←ready41]
  decide +kernel

def rows42 : List (List ℕ) := [[6,5,3,3,2,1,1,1,1,1,1],[6,5,3,3,2,2,1,1,1,1],[6,5,3,3,2,2,2,1,1],[6,5,3,3,2,2,2,2],[6,5,3,3,3,1,1,1,1,1],[6,5,3,3,3,2,1,1,1],[6,5,3,3,3,2,2,1],[6,5,3,3,3,3,1,1],[6,5,3,3,3,3,2],[6,5,4,1,1,1,1,1,1,1,1,1,1],[6,5,4,2,1,1,1,1,1,1,1,1],[6,5,4,2,2,1,1,1,1,1,1],[6,5,4,2,2,2,1,1,1,1],[6,5,4,2,2,2,2,1,1],[6,5,4,2,2,2,2,2],[6,5,4,3,1,1,1,1,1,1,1]]
theorem src42 : rows42.all sourceCheck = true := by decide +kernel
theorem norm42 : (rows42.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos42 : (rows42.map (finiteEnergyTerm 25 X true)).sum = (6025131898788429938294784000 : ℤ) := by decide +kernel
theorem neg42 : (rows42.map (finiteEnergyTerm 25 X false)).sum = (6025131898788429938294784000 : ℤ) := by decide +kernel
theorem trg42 : rows42.all targetCheck = true := by decide +kernel

def rows43 : List (List ℕ) := [[6,5,4,3,2,1,1,1,1,1],[6,5,4,3,2,2,1,1,1],[6,5,4,3,2,2,2,1],[6,5,4,3,3,1,1,1,1],[6,5,4,3,3,2,1,1],[6,5,4,3,3,2,2],[6,5,4,3,3,3,1],[6,5,4,4,1,1,1,1,1,1],[6,5,4,4,2,1,1,1,1],[6,5,4,4,2,2,1,1],[6,5,4,4,2,2,2],[6,5,4,4,3,1,1,1],[6,5,4,4,3,2,1],[6,5,4,4,3,3],[6,5,4,4,4,1,1],[6,5,4,4,4,2]]
theorem src43 : rows43.all sourceCheck = true := by decide +kernel
theorem norm43 : (rows43.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos43 : (rows43.map (finiteEnergyTerm 25 X true)).sum = (1421138340812786856099840000 : ℤ) := by decide +kernel
theorem neg43 : (rows43.map (finiteEnergyTerm 25 X false)).sum = (1421138340812786856099840000 : ℤ) := by decide +kernel
theorem trg43 : rows43.all targetCheck = true := by decide +kernel

def rows44 : List (List ℕ) := [[6,5,5,1,1,1,1,1,1,1,1,1],[6,5,5,2,1,1,1,1,1,1,1],[6,5,5,2,2,1,1,1,1,1],[6,5,5,2,2,2,1,1,1],[6,5,5,2,2,2,2,1],[6,5,5,3,1,1,1,1,1,1],[6,5,5,3,2,1,1,1,1],[6,5,5,3,2,2,1,1],[6,5,5,3,2,2,2],[6,5,5,3,3,1,1,1],[6,5,5,3,3,2,1],[6,5,5,3,3,3],[6,5,5,4,1,1,1,1,1],[6,5,5,4,2,1,1,1],[6,5,5,4,2,2,1],[6,5,5,4,3,1,1]]
theorem src44 : rows44.all sourceCheck = true := by decide +kernel
theorem norm44 : (rows44.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos44 : (rows44.map (finiteEnergyTerm 25 X true)).sum = (761566600331054838448128000 : ℤ) := by decide +kernel
theorem neg44 : (rows44.map (finiteEnergyTerm 25 X false)).sum = (761566600331054838448128000 : ℤ) := by decide +kernel
theorem trg44 : rows44.all targetCheck = true := by decide +kernel

def rows45 : List (List ℕ) := [[6,5,5,4,3,2],[6,5,5,4,4,1],[6,5,5,5,1,1,1,1],[6,5,5,5,2,1,1],[6,5,5,5,2,2],[6,5,5,5,3,1],[6,5,5,5,4],[6,6,1,1,1,1,1,1,1,1,1,1,1,1,1],[6,6,2,1,1,1,1,1,1,1,1,1,1,1],[6,6,2,2,1,1,1,1,1,1,1,1,1],[6,6,2,2,2,1,1,1,1,1,1,1],[6,6,2,2,2,2,1,1,1,1,1],[6,6,2,2,2,2,2,1,1,1],[6,6,2,2,2,2,2,2,1],[6,6,3,1,1,1,1,1,1,1,1,1,1],[6,6,3,2,1,1,1,1,1,1,1,1]]
theorem src45 : rows45.all sourceCheck = true := by decide +kernel
theorem norm45 : (rows45.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos45 : (rows45.map (finiteEnergyTerm 25 X true)).sum = (683979987873751349638201344000 : ℤ) := by decide +kernel
theorem neg45 : (rows45.map (finiteEnergyTerm 25 X false)).sum = (683979987873751349638201344000 : ℤ) := by decide +kernel
theorem trg45 : rows45.all targetCheck = true := by
  unfold targetCheck
  rw [←ready45]
  decide +kernel

def rows46 : List (List ℕ) := [[6,6,3,2,2,1,1,1,1,1,1],[6,6,3,2,2,2,1,1,1,1],[6,6,3,2,2,2,2,1,1],[6,6,3,2,2,2,2,2],[6,6,3,3,1,1,1,1,1,1,1],[6,6,3,3,2,1,1,1,1,1],[6,6,3,3,2,2,1,1,1],[6,6,3,3,2,2,2,1],[6,6,3,3,3,1,1,1,1],[6,6,3,3,3,2,1,1],[6,6,3,3,3,2,2],[6,6,3,3,3,3,1],[6,6,4,1,1,1,1,1,1,1,1,1],[6,6,4,2,1,1,1,1,1,1,1],[6,6,4,2,2,1,1,1,1,1],[6,6,4,2,2,2,1,1,1]]
theorem src46 : rows46.all sourceCheck = true := by decide +kernel
theorem norm46 : (rows46.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos46 : (rows46.map (finiteEnergyTerm 25 X true)).sum = (180067359497515704306892800000 : ℤ) := by decide +kernel
theorem neg46 : (rows46.map (finiteEnergyTerm 25 X false)).sum = (180067359497515704306892800000 : ℤ) := by decide +kernel
theorem trg46 : rows46.all targetCheck = true := by decide +kernel

def rows47 : List (List ℕ) := [[6,6,4,2,2,2,2,1],[6,6,4,3,1,1,1,1,1,1],[6,6,4,3,2,1,1,1,1],[6,6,4,3,2,2,1,1],[6,6,4,3,2,2,2],[6,6,4,3,3,1,1,1],[6,6,4,3,3,2,1],[6,6,4,3,3,3],[6,6,4,4,1,1,1,1,1],[6,6,4,4,2,1,1,1],[6,6,4,4,2,2,1],[6,6,4,4,3,1,1],[6,6,4,4,3,2],[6,6,4,4,4,1],[6,6,5,1,1,1,1,1,1,1,1],[6,6,5,2,1,1,1,1,1,1]]
theorem src47 : rows47.all sourceCheck = true := by decide +kernel
theorem norm47 : (rows47.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos47 : (rows47.map (finiteEnergyTerm 25 X true)).sum = (4945438946133932318392320000 : ℤ) := by decide +kernel
theorem neg47 : (rows47.map (finiteEnergyTerm 25 X false)).sum = (4945438946133932318392320000 : ℤ) := by decide +kernel
theorem trg47 : rows47.all targetCheck = true := by decide +kernel

def rows48 : List (List ℕ) := [[6,6,5,2,2,1,1,1,1],[6,6,5,2,2,2,1,1],[6,6,5,2,2,2,2],[6,6,5,3,1,1,1,1,1],[6,6,5,3,2,1,1,1],[6,6,5,3,2,2,1],[6,6,5,3,3,1,1],[6,6,5,3,3,2],[6,6,5,4,1,1,1,1],[6,6,5,4,2,1,1],[6,6,5,4,2,2],[6,6,5,4,3,1],[6,6,5,4,4],[6,6,5,5,1,1,1],[6,6,5,5,2,1],[6,6,5,5,3]]
theorem src48 : rows48.all sourceCheck = true := by decide +kernel
theorem norm48 : (rows48.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos48 : (rows48.map (finiteEnergyTerm 25 X true)).sum = (786452818552532836024320000 : ℤ) := by decide +kernel
theorem neg48 : (rows48.map (finiteEnergyTerm 25 X false)).sum = (786452818552532836024320000 : ℤ) := by decide +kernel
theorem trg48 : rows48.all targetCheck = true := by decide +kernel

def rows49 : List (List ℕ) := [[6,6,6,1,1,1,1,1,1,1],[6,6,6,2,1,1,1,1,1],[6,6,6,2,2,1,1,1],[6,6,6,2,2,2,1],[6,6,6,3,1,1,1,1],[6,6,6,3,2,1,1],[6,6,6,3,2,2],[6,6,6,3,3,1],[6,6,6,4,1,1,1],[6,6,6,4,2,1],[6,6,6,4,3],[6,6,6,5,1,1],[6,6,6,5,2],[6,6,6,6,1],[7,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]
theorem src49 : rows49.all sourceCheck = true := by decide +kernel
theorem norm49 : (rows49.map (sourceTerm 25 X)).sum = (4537650521082691584000 : ℤ) := by decide +kernel
theorem pos49 : (rows49.map (finiteEnergyTerm 25 X true)).sum = (59491621251820743150893638090752000 : ℤ) := by decide +kernel
theorem neg49 : (rows49.map (finiteEnergyTerm 25 X false)).sum = (59491555530959077672657719656448000 : ℤ) := by decide +kernel
theorem trg49 : rows49.all targetCheck = true := by decide +kernel

def rows50 : List (List ℕ) := [[7,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1],[7,2,2,2,2,1,1,1,1,1,1,1,1,1,1],[7,2,2,2,2,2,1,1,1,1,1,1,1,1],[7,2,2,2,2,2,2,1,1,1,1,1,1],[7,2,2,2,2,2,2,2,1,1,1,1],[7,2,2,2,2,2,2,2,2,1,1],[7,2,2,2,2,2,2,2,2,2],[7,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,2,2,1,1,1,1,1,1,1,1,1,1,1],[7,3,2,2,2,1,1,1,1,1,1,1,1,1],[7,3,2,2,2,2,1,1,1,1,1,1,1],[7,3,2,2,2,2,2,1,1,1,1,1],[7,3,2,2,2,2,2,2,1,1,1],[7,3,2,2,2,2,2,2,2,1]]
theorem src50 : rows50.all sourceCheck = true := by decide +kernel
theorem norm50 : (rows50.map (sourceTerm 25 X)).sum = (244925333273145507840000 : ℤ) := by decide +kernel
theorem pos50 : (rows50.map (finiteEnergyTerm 25 X true)).sum = (16147702916205048281628609085440000 : ℤ) := by decide +kernel
theorem neg50 : (rows50.map (finiteEnergyTerm 25 X false)).sum = (16144451530949076666546797936640000 : ℤ) := by decide +kernel
theorem trg50 : rows50.all targetCheck = true := by decide +kernel

def rows51 : List (List ℕ) := [[7,3,3,1,1,1,1,1,1,1,1,1,1,1,1],[7,3,3,2,1,1,1,1,1,1,1,1,1,1],[7,3,3,2,2,1,1,1,1,1,1,1,1],[7,3,3,2,2,2,1,1,1,1,1,1],[7,3,3,2,2,2,2,1,1,1,1],[7,3,3,2,2,2,2,2,1,1],[7,3,3,2,2,2,2,2,2],[7,3,3,3,1,1,1,1,1,1,1,1,1],[7,3,3,3,2,1,1,1,1,1,1,1],[7,3,3,3,2,2,1,1,1,1,1],[7,3,3,3,2,2,2,1,1,1],[7,3,3,3,2,2,2,2,1],[7,3,3,3,3,1,1,1,1,1,1],[7,3,3,3,3,2,1,1,1,1],[7,3,3,3,3,2,2,1,1],[7,3,3,3,3,2,2,2]]
theorem src51 : rows51.all sourceCheck = true := by decide +kernel
theorem norm51 : (rows51.map (sourceTerm 25 X)).sum = (860285836411860418560000 : ℤ) := by decide +kernel
theorem pos51 : (rows51.map (finiteEnergyTerm 25 X true)).sum = (50402152726907097707572101120000 : ℤ) := by decide +kernel
theorem neg51 : (rows51.map (finiteEnergyTerm 25 X false)).sum = (50416254574793017775043379200000 : ℤ) := by decide +kernel
theorem trg51 : rows51.all targetCheck = true := by decide +kernel

def rows52 : List (List ℕ) := [[7,3,3,3,3,3,1,1,1],[7,3,3,3,3,3,2,1],[7,3,3,3,3,3,3],[7,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,4,2,1,1,1,1,1,1,1,1,1,1,1,1],[7,4,2,2,1,1,1,1,1,1,1,1,1,1],[7,4,2,2,2,1,1,1,1,1,1,1,1],[7,4,2,2,2,2,1,1,1,1,1,1],[7,4,2,2,2,2,2,1,1,1,1],[7,4,2,2,2,2,2,2,1,1],[7,4,2,2,2,2,2,2,2],[7,4,3,1,1,1,1,1,1,1,1,1,1,1],[7,4,3,2,1,1,1,1,1,1,1,1,1],[7,4,3,2,2,1,1,1,1,1,1,1],[7,4,3,2,2,2,1,1,1,1,1],[7,4,3,2,2,2,2,1,1,1]]
theorem src52 : rows52.all sourceCheck = true := by decide +kernel
theorem norm52 : (rows52.map (sourceTerm 25 X)).sum = (14049825544942387200000 : ℤ) := by decide +kernel
theorem pos52 : (rows52.map (finiteEnergyTerm 25 X true)).sum = (1077245749364755431036026880000 : ℤ) := by decide +kernel
theorem neg52 : (rows52.map (finiteEnergyTerm 25 X false)).sum = (1077244158492201419098030080000 : ℤ) := by decide +kernel
theorem trg52 : rows52.all targetCheck = true := by decide +kernel

def rows53 : List (List ℕ) := [[7,4,3,2,2,2,2,2,1],[7,4,3,3,1,1,1,1,1,1,1,1],[7,4,3,3,2,1,1,1,1,1,1],[7,4,3,3,2,2,1,1,1,1],[7,4,3,3,2,2,2,1,1],[7,4,3,3,2,2,2,2],[7,4,3,3,3,1,1,1,1,1],[7,4,3,3,3,2,1,1,1],[7,4,3,3,3,2,2,1],[7,4,3,3,3,3,1,1],[7,4,3,3,3,3,2],[7,4,4,1,1,1,1,1,1,1,1,1,1],[7,4,4,2,1,1,1,1,1,1,1,1],[7,4,4,2,2,1,1,1,1,1,1],[7,4,4,2,2,2,1,1,1,1],[7,4,4,2,2,2,2,1,1]]
theorem src53 : rows53.all sourceCheck = true := by decide +kernel
theorem norm53 : (rows53.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos53 : (rows53.map (finiteEnergyTerm 25 X true)).sum = (373826024179591702118400000 : ℤ) := by decide +kernel
theorem neg53 : (rows53.map (finiteEnergyTerm 25 X false)).sum = (373826024179591702118400000 : ℤ) := by decide +kernel
theorem trg53 : rows53.all targetCheck = true := by decide +kernel

def rows54 : List (List ℕ) := [[7,4,4,2,2,2,2,2],[7,4,4,3,1,1,1,1,1,1,1],[7,4,4,3,2,1,1,1,1,1],[7,4,4,3,2,2,1,1,1],[7,4,4,3,2,2,2,1],[7,4,4,3,3,1,1,1,1],[7,4,4,3,3,2,1,1],[7,4,4,3,3,2,2],[7,4,4,3,3,3,1],[7,4,4,4,1,1,1,1,1,1],[7,4,4,4,2,1,1,1,1],[7,4,4,4,2,2,1,1],[7,4,4,4,2,2,2],[7,4,4,4,3,1,1,1],[7,4,4,4,3,2,1],[7,4,4,4,3,3]]
theorem src54 : rows54.all sourceCheck = true := by decide +kernel
theorem norm54 : (rows54.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos54 : (rows54.map (finiteEnergyTerm 25 X true)).sum = (0 : ℤ) := by decide +kernel
theorem neg54 : (rows54.map (finiteEnergyTerm 25 X false)).sum = (0 : ℤ) := by decide +kernel
theorem trg54 : rows54.all targetCheck = true := by decide +kernel

def rows55 : List (List ℕ) := [[7,4,4,4,4,1,1],[7,4,4,4,4,2],[7,5,1,1,1,1,1,1,1,1,1,1,1,1,1],[7,5,2,1,1,1,1,1,1,1,1,1,1,1],[7,5,2,2,1,1,1,1,1,1,1,1,1],[7,5,2,2,2,1,1,1,1,1,1,1],[7,5,2,2,2,2,1,1,1,1,1],[7,5,2,2,2,2,2,1,1,1],[7,5,2,2,2,2,2,2,1],[7,5,3,1,1,1,1,1,1,1,1,1,1],[7,5,3,2,1,1,1,1,1,1,1,1],[7,5,3,2,2,1,1,1,1,1,1],[7,5,3,2,2,2,1,1,1,1],[7,5,3,2,2,2,2,1,1],[7,5,3,2,2,2,2,2],[7,5,3,3,1,1,1,1,1,1,1]]
theorem src55 : rows55.all sourceCheck = true := by decide +kernel
theorem norm55 : (rows55.map (sourceTerm 25 X)).sum = (419532773477342773248000 : ℤ) := by decide +kernel
theorem pos55 : (rows55.map (finiteEnergyTerm 25 X true)).sum = (21647208124598608141986299904000 : ℤ) := by decide +kernel
theorem neg55 : (rows55.map (finiteEnergyTerm 25 X false)).sum = (21674949310962612822711730176000 : ℤ) := by decide +kernel
theorem trg55 : rows55.all targetCheck = true := by decide +kernel

def rows56 : List (List ℕ) := [[7,5,3,3,2,1,1,1,1,1],[7,5,3,3,2,2,1,1,1],[7,5,3,3,2,2,2,1],[7,5,3,3,3,1,1,1,1],[7,5,3,3,3,2,1,1],[7,5,3,3,3,2,2],[7,5,3,3,3,3,1],[7,5,4,1,1,1,1,1,1,1,1,1],[7,5,4,2,1,1,1,1,1,1,1],[7,5,4,2,2,1,1,1,1,1],[7,5,4,2,2,2,1,1,1],[7,5,4,2,2,2,2,1],[7,5,4,3,1,1,1,1,1,1],[7,5,4,3,2,1,1,1,1],[7,5,4,3,2,2,1,1],[7,5,4,3,2,2,2]]
theorem src56 : rows56.all sourceCheck = true := by decide +kernel
theorem norm56 : (rows56.map (sourceTerm 25 X)).sum = (229795704345644236800000 : ℤ) := by decide +kernel
theorem pos56 : (rows56.map (finiteEnergyTerm 25 X true)).sum = (1384090479348278120939520000 : ℤ) := by decide +kernel
theorem neg56 : (rows56.map (finiteEnergyTerm 25 X false)).sum = (1388992787707651864657920000 : ℤ) := by decide +kernel
theorem trg56 : rows56.all targetCheck = true := by decide +kernel

def rows57 : List (List ℕ) := [[7,5,4,3,3,1,1,1],[7,5,4,3,3,2,1],[7,5,4,3,3,3],[7,5,4,4,1,1,1,1,1],[7,5,4,4,2,1,1,1],[7,5,4,4,2,2,1],[7,5,4,4,3,1,1],[7,5,4,4,3,2],[7,5,4,4,4,1],[7,5,5,1,1,1,1,1,1,1,1],[7,5,5,2,1,1,1,1,1,1],[7,5,5,2,2,1,1,1,1],[7,5,5,2,2,2,1,1],[7,5,5,2,2,2,2],[7,5,5,3,1,1,1,1,1],[7,5,5,3,2,1,1,1]]
theorem src57 : rows57.all sourceCheck = true := by decide +kernel
theorem norm57 : (rows57.map (sourceTerm 25 X)).sum = (121275855395476733952000 : ℤ) := by decide +kernel
theorem pos57 : (rows57.map (finiteEnergyTerm 25 X true)).sum = (4761711750127710412210176000 : ℤ) := by decide +kernel
theorem neg57 : (rows57.map (finiteEnergyTerm 25 X false)).sum = (4831535127996051894042624000 : ℤ) := by decide +kernel
theorem trg57 : rows57.all targetCheck = true := by decide +kernel

def rows58 : List (List ℕ) := [[7,5,5,3,2,2,1],[7,5,5,3,3,1,1],[7,5,5,3,3,2],[7,5,5,4,1,1,1,1],[7,5,5,4,2,1,1],[7,5,5,4,2,2],[7,5,5,4,3,1],[7,5,5,4,4],[7,5,5,5,1,1,1],[7,5,5,5,2,1],[7,5,5,5,3],[7,6,1,1,1,1,1,1,1,1,1,1,1,1],[7,6,2,1,1,1,1,1,1,1,1,1,1],[7,6,2,2,1,1,1,1,1,1,1,1],[7,6,2,2,2,1,1,1,1,1,1],[7,6,2,2,2,2,1,1,1,1]]
theorem src58 : rows58.all sourceCheck = true := by decide +kernel
theorem norm58 : (rows58.map (sourceTerm 25 X)).sum = (569236787621924438016000 : ℤ) := by decide +kernel
theorem pos58 : (rows58.map (finiteEnergyTerm 25 X true)).sum = (22988510104546965827616768000 : ℤ) := by decide +kernel
theorem neg58 : (rows58.map (finiteEnergyTerm 25 X false)).sum = (22976723554591500098076672000 : ℤ) := by decide +kernel
theorem trg58 : rows58.all targetCheck = true := by decide +kernel

def rows59 : List (List ℕ) := [[7,6,2,2,2,2,2,1,1],[7,6,2,2,2,2,2,2],[7,6,3,1,1,1,1,1,1,1,1,1],[7,6,3,2,1,1,1,1,1,1,1],[7,6,3,2,2,1,1,1,1,1],[7,6,3,2,2,2,1,1,1],[7,6,3,2,2,2,2,1],[7,6,3,3,1,1,1,1,1,1],[7,6,3,3,2,1,1,1,1],[7,6,3,3,2,2,1,1],[7,6,3,3,2,2,2],[7,6,3,3,3,1,1,1],[7,6,3,3,3,2,1],[7,6,3,3,3,3],[7,6,4,1,1,1,1,1,1,1,1],[7,6,4,2,1,1,1,1,1,1]]
theorem src59 : rows59.all sourceCheck = true := by decide +kernel
theorem norm59 : (rows59.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos59 : (rows59.map (finiteEnergyTerm 25 X true)).sum = (27911769257407126752460800000 : ℤ) := by decide +kernel
theorem neg59 : (rows59.map (finiteEnergyTerm 25 X false)).sum = (27911769257407126752460800000 : ℤ) := by decide +kernel
theorem trg59 : rows59.all targetCheck = true := by decide +kernel

def rows60 : List (List ℕ) := [[7,6,4,2,2,1,1,1,1],[7,6,4,2,2,2,1,1],[7,6,4,2,2,2,2],[7,6,4,3,1,1,1,1,1],[7,6,4,3,2,1,1,1],[7,6,4,3,2,2,1],[7,6,4,3,3,1,1],[7,6,4,3,3,2],[7,6,4,4,1,1,1,1],[7,6,4,4,2,1,1],[7,6,4,4,2,2],[7,6,4,4,3,1],[7,6,4,4,4],[7,6,5,1,1,1,1,1,1,1],[7,6,5,2,1,1,1,1,1],[7,6,5,2,2,1,1,1]]
theorem src60 : rows60.all sourceCheck = true := by decide +kernel
theorem norm60 : (rows60.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos60 : (rows60.map (finiteEnergyTerm 25 X true)).sum = (617284724546472671969280000 : ℤ) := by decide +kernel
theorem neg60 : (rows60.map (finiteEnergyTerm 25 X false)).sum = (617284724546472671969280000 : ℤ) := by decide +kernel
theorem trg60 : rows60.all targetCheck = true := by decide +kernel

def rows61 : List (List ℕ) := [[7,6,5,2,2,2,1],[7,6,5,3,1,1,1,1],[7,6,5,3,2,1,1],[7,6,5,3,2,2],[7,6,5,3,3,1],[7,6,5,4,1,1,1],[7,6,5,4,2,1],[7,6,5,4,3],[7,6,5,5,1,1],[7,6,5,5,2],[7,6,6,1,1,1,1,1,1],[7,6,6,2,1,1,1,1],[7,6,6,2,2,1,1],[7,6,6,2,2,2],[7,6,6,3,1,1,1],[7,6,6,3,2,1]]
theorem src61 : rows61.all sourceCheck = true := by decide +kernel
theorem norm61 : (rows61.map (sourceTerm 25 X)).sum = (0 : ℤ) := by decide +kernel
theorem pos61 : (rows61.map (finiteEnergyTerm 25 X true)).sum = (175040859326371159080960000 : ℤ) := by decide +kernel
theorem neg61 : (rows61.map (finiteEnergyTerm 25 X false)).sum = (175040859326371159080960000 : ℤ) := by decide +kernel
theorem trg61 : rows61.all targetCheck = true := by decide +kernel

def rows62 : List (List ℕ) := [[7,6,6,3,3],[7,6,6,4,1,1],[7,6,6,4,2],[7,6,6,5,1],[7,6,6,6],[7,7,1,1,1,1,1,1,1,1,1,1,1],[7,7,2,1,1,1,1,1,1,1,1,1],[7,7,2,2,1,1,1,1,1,1,1],[7,7,2,2,2,1,1,1,1,1],[7,7,2,2,2,2,1,1,1],[7,7,2,2,2,2,2,1],[7,7,3,1,1,1,1,1,1,1,1],[7,7,3,2,1,1,1,1,1,1],[7,7,3,2,2,1,1,1,1],[7,7,3,2,2,2,1,1],[7,7,3,2,2,2,2]]
theorem src62 : rows62.all sourceCheck = true := by decide +kernel
theorem norm62 : (rows62.map (sourceTerm 25 X)).sum = (382501537806821621760000 : ℤ) := by decide +kernel
theorem pos62 : (rows62.map (finiteEnergyTerm 25 X true)).sum = (252344737052079864561008640000 : ℤ) := by decide +kernel
theorem neg62 : (rows62.map (finiteEnergyTerm 25 X false)).sum = (251339509432901550735360000000 : ℤ) := by decide +kernel
theorem trg62 : rows62.all targetCheck = true := by decide +kernel

def rows63 : List (List ℕ) := [[7,7,3,3,1,1,1,1,1],[7,7,3,3,2,1,1,1],[7,7,3,3,2,2,1],[7,7,3,3,3,1,1],[7,7,3,3,3,2],[7,7,4,1,1,1,1,1,1,1],[7,7,4,2,1,1,1,1,1],[7,7,4,2,2,1,1,1],[7,7,4,2,2,2,1],[7,7,4,3,1,1,1,1],[7,7,4,3,2,1,1],[7,7,4,3,2,2],[7,7,4,3,3,1],[7,7,4,4,1,1,1],[7,7,4,4,2,1],[7,7,4,4,3]]
theorem src63 : rows63.all sourceCheck = true := by decide +kernel
theorem norm63 : (rows63.map (sourceTerm 25 X)).sum = (106300053710910259200000 : ℤ) := by decide +kernel
theorem pos63 : (rows63.map (finiteEnergyTerm 25 X true)).sum = (44299430786819004825600000 : ℤ) := by decide +kernel
theorem neg63 : (rows63.map (finiteEnergyTerm 25 X false)).sum = (40897829068069876531200000 : ℤ) := by decide +kernel
theorem trg63 : rows63.all targetCheck = true := by decide +kernel

def rows64 : List (List ℕ) := [[7,7,5,1,1,1,1,1,1],[7,7,5,2,1,1,1,1],[7,7,5,2,2,1,1],[7,7,5,2,2,2],[7,7,5,3,1,1,1],[7,7,5,3,2,1],[7,7,5,3,3],[7,7,5,4,1,1],[7,7,5,4,2],[7,7,5,5,1],[7,7,6,1,1,1,1,1],[7,7,6,2,1,1,1],[7,7,6,2,2,1],[7,7,6,3,1,1],[7,7,6,3,2],[7,7,6,4,1]]
theorem src64 : rows64.all sourceCheck = true := by decide +kernel
theorem norm64 : (rows64.map (sourceTerm 25 X)).sum = (455839642089726935040000 : ℤ) := by decide +kernel
theorem pos64 : (rows64.map (finiteEnergyTerm 25 X true)).sum = (492357462306026170613760000 : ℤ) := by decide +kernel
theorem neg64 : (rows64.map (finiteEnergyTerm 25 X false)).sum = (430768461774791953612800000 : ℤ) := by decide +kernel
theorem trg64 : rows64.all targetCheck = true := by decide +kernel


#print axioms trg64
end
end KiwiLean.S0047.FiniteAtlas25
