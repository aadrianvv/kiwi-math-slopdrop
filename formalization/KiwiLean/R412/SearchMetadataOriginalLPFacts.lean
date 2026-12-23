import KiwiLean.R412.SearchMetadataLPFactsCore
import KiwiLean.R412.SearchMetadataLPProjection
import KiwiLean.R412.SearchTapeTrueSystem

/-! Reidentify the actual gate's complete measured row system with the
original prepared row's LP, even if the LP has no feasible point. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 260000
set_option quotPrecheck false
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
local notation "C" => (a.w.toCode p scr a.o List.mem_finRange)
local notation "rowSys" => a.w.printedMatrix a.z.2.key.standardPrint List.mem_finRange a.o
local notation "visits" => (a.w.listing a.z.2.key.standardPrint List.mem_finRange).visit
attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.PreparedRow.listing
  Shape.PreparedRow.rawWidth Shape.rowSteps Shape.ruledAt Shape.siteAt Fintype.card
omit [Fintype V] [Fintype E] in
theorem originalLPFacts : OriginalLPFacts C := by
  let facts := a.true_system p scr
  have ep := a.w.source_problem_projection p scr a.o List.mem_finRange
  have eo := a.w.source_order_projection p scr a.o List.mem_finRange
  have ew := a.w.source_bits_projection p scr a.o List.mem_finRange
  have h := OriginalLPFacts.from_source C rowSys visits a.w.rawWidth ep eo ew
    facts.2.2.1 facts.1 facts.2.1
  exact h
#print axioms originalLPFacts
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
