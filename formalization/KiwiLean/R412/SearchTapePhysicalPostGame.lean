import KiwiLean.R412.SearchTapeClockedReceipt
import KiwiLean.R412.SearchTapeRetainedRun
import KiwiLean.R412.SearchTapeConcreteReport
import KiwiLean.R412.SearchTapePhysicalGateCosts
import KiwiLean.R412.SearchTapePhysicalReportFees

/-! Exact terminal report and its charge on the *retained optimizer
record*. Both its signed geometry and the previous metric come from the
same real gate invocation, including failing or malformed candidate rows. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p scr a.o List.mem_finRange)
local notation "m" => a.w.numCols
local notation "N" => Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "M" => (4096*(C).j)
local notation "A" => cutBound N (Fintype.card X)
local notation "cart" => a.publishedCart p scr M
local notation "rowSys" => a.w.printedMatrix a.z.2.key.standardPrint List.mem_finRange a.o
local notation "visits" => (a.w.listing a.z.2.key.standardPrint List.mem_finRange).visit
local notation "TB" => a.w.rawTables a.z.2.key.standardWords (Route.candidates a.z.2.key.RawRays) a.o
  (a.w.listing a.z.2.key.standardPrint List.mem_finRange).column.toEmbedding
local notation "MN" => a.w.renderMenu scr
attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.rowSteps Shape.ruledAt Shape.siteAt Shape.PreparedRow.rawTables Shape.PreparedRow.renderMenu Shape.PreparedRow.listing
local notation "dev" => a.publishedReport p scr

theorem reached_report (rows:List RawLine) (actual:linesView rows=namedView rowSys visits)
    (cap rwid:ℕ) (nz:1≤rwid) (fits:∀v∈rows,v.cells.length≤cap ∧ v.Fits rwid)
    (sh:SupplySheet X a.z.2.key.Cells (outer m A) M N (C).l (C).steps (2*((C).l+4))) (u:Fin (outer m A)→Kit.Script X M N (C).steps)
    (U:∀j i z slot ek x,value (sh.clockWord (cart).eq (j,i,some z,slot,ek,x)).1=(((u j) i).1 z slot ek x).val)
    (V:∀j i slot ek x,value (sh.clockWord (cart).eq (j,i,none,slot,ek,x)).1=(((u j) i).2 slot ek x).val)
    (q:ActiveRecord (TapeStage X M) m) (live:((cart).attempt (C).positive a.w.rawWidth A rows sh).1=some (some q))
    (st:TapeStage X M) (kept:q.2=some st):
    a.ClockedReceipt p scr rows.length q.1 st:=by
  obtain ⟨ok,_,sz,fromRun⟩:=(a.physical_gate_cost p scr rows actual cap rwid nz fits sh u U V).2 q live
  have from':=ProducedBy.kept_stage fromRun kept
  obtain ⟨canonical,O⟩:=a.physical_kept_table p scr rows.length sh u U V q.1 st ok sz from'
  exact a.receipt_on_same_clock p scr rows.length q.1 st ok sz canonical O
#print axioms reached_report
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
