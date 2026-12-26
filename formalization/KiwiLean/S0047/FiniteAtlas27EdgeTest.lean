import KiwiLean.S0047.FiniteAtlas27Data
import KiwiLean.S0047.FiniteTwentySevenEdges

/-! The two-column exception at degree 27 needs just fifty classes
once the source character and its two complete energies are known. -/
namespace KiwiLean.S0047.FiniteAtlas27
open OAI.Saxl YoungDiagram FiniteCore FiniteCore.TwentySeven Shape
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem test_edge : listCheck 27 scanEndpoint U entries (fun _ => 50) edge = true := by
  decide +kernel

#print axioms test_edge
end
end KiwiLean.S0047.FiniteAtlas27
