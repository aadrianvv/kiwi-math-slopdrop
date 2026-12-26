import KiwiLean.S0047.Finite26DirectAgrees
import KiwiLean.S0047.Middle27CatalogueRead

/-! The portable read is the *genuine* transposed-target evaluator on the original reduced cycle type. -/
namespace KiwiLean.S0047.Middle27Genuine
open Finset YoungDiagram OAI.Saxl Shape
noncomputable section

theorem actual_y : y = shortTarget 27 directEndpoint targetRows := by
  funext u
  have short : readRow targetRows 0 < targetRows.length := by decide
  have turned : turnedRows targetRows=[14,13] := by decide
  simp only [y,shortTarget,ite_eq_left short,turned,FiniteAtlas26.Compact.direct_agrees,Middle27True.eps]

#print axioms actual_y
end
end KiwiLean.S0047.Middle27Genuine
