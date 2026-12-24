import KiwiLean.R412.SearchTapeTerminalAtPoint
import KiwiLean.R412.SearchTapeChosenTerminal
import KiwiLean.R412.SearchMetadataRollReadback
import KiwiLean.R412.SearchTapeExpectedListBounds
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
local notation "P" => (a.expectedPage H scr p)
local notation "M" => (4096*(C).j)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p scr M
local notation "dev" => a.publishedReport p scr
attribute [local irreducible] Fintype.card Snapshot.ordinals rollCode expectedLottery
  publishedCart publishedReport senderForCode Shape.PreparedRow.printedMatrix Shape.PreparedRow.listing Shape.PreparedRow.rawTables physicalTerminalAt
private theorem moveDraw {α β:Type} (f g:α≃β) (e:f=g) (b:α) (claim:β→Prop) (ok:claim (g b)):claim (f b):=by
  subst g;exact ok
set_option linter.defProp false in
def originalStateTerminal (placed:placementBook H a.z.2.key=some p) (bits:Word) (b:CoinField (C).words)
    (terminal:a.TerminalReceipt p scr placed bits b) :=
  let f:=rollCode C (P).img.points (books).es.data (P).keys.points.2 (books).es.total
    (a.originPointCount p scr) (a.originEdgeCount p scr)
  let g:=a.expectedLottery p scr
  let e:=a.originalRollMap p scr (a.originPointCount p scr) (a.originEdgeCount p scr)
  let claim:=a.physicalTerminalAt p scr placed bits b
  moveDraw f g e b claim (a.physicalTerminal_origin p scr placed bits b terminal)
#print axioms originalStateTerminal
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
