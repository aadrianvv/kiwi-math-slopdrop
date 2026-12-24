import KiwiLean.R412.SearchTapePhysicalCartRates
import KiwiLean.R412.SearchTapePriceRowWidth
import KiwiLean.R412.SearchTapeTrueSystem
import KiwiLean.R412.SearchTapePageGameCost
import KiwiLean.R412.SearchTapeNamedGateCost

/-! A physical LP row, clock scripts and the actual coin addresses.
No postulated selector, solver, bounded feasible point or admissible
separation row is needed. Also covers every unsuccessful guard branch. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 450000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p scr a.o List.mem_finRange)
local notation "m" => a.w.numCols
local notation "N" => Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "M" => (4096*(C).j)
local notation "A" => cutBound N (Fintype.card X)
local notation "K" => (Classical.choose minCost_power)
local notation "cart" => a.publishedCart p scr M
local notation "rowSys" => a.w.printedMatrix a.z.2.key.standardPrint List.mem_finRange a.o
local notation "visits" => (a.w.listing a.z.2.key.standardPrint List.mem_finRange).visit
local notation "bank" => a.w.rawTables a.z.2.key.standardWords (Route.candidates a.z.2.key.RawRays) a.o (a.w.listing a.z.2.key.standardPrint List.mem_finRange).column.toEmbedding
attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.PreparedRow.listing Shape.PreparedRow.rawTables Shape.rowSteps Shape.ruledAt Shape.siteAt
set_option linter.defProp false in
def physical_gate_cost (rows:List RawLine) (actual:linesView rows=namedView (rowSys) (visits))
    (cap rwid:ℕ) (nz:1≤rwid) (fits:∀v∈rows,v.cells.length≤cap ∧ v.Fits rwid)
    (sh:SupplySheet X a.z.2.key.Cells (outer m A) M N (C).l (C).steps (2*((C).l+4))) (u:Fin (outer m A)→Kit.Script X M N (C).steps)
    (U:∀j i z slot ek x,value (sh.clockWord (cart).eq (j,i,some z,slot,ek,x)).1=(((u j) i).1 z slot ek x).val)
    (V:∀j i slot ek x,value (sh.clockWord (cart).eq (j,i,none,slot,ek,x)).1=(((u j) i).2 slot ek x).val) :=
  let facts:=a.true_system p scr
  let sz:=a.lpWidth rows.length
  let rate:=a.cartRate N M sz
  (cart).named_limits (C).positive (bank) (a.publishedCart_topology p scr M) (rowSys) (visits)
    facts.2.2.1 a.w.rawWidth A K rows actual facts.1 facts.2.1 facts.2.2.2 (by unfold cutBound;omega) rfl
    cap rwid nz fits (Classical.choose_spec minCost_power) sh u U V rate rate
    (fun v ok hs=>a.true_cart_rates p scr M sz v ok hs)

/- Every retained old table is the actual full physical clock run. -/
set_option linter.defProp false in
def physical_kept_table (rows:ℕ)
    (sh:SupplySheet X a.z.2.key.Cells (outer m A) M N (C).l (C).steps (2*((C).l+4))) (u:Fin (outer m A)→Kit.Script X M N (C).steps)
    (U:∀j i z slot ek x,value (sh.clockWord (cart).eq (j,i,some z,slot,ek,x)).1=(((u j) i).1 z slot ek x).val)
    (V:∀j i slot ek x,value (sh.clockWord (cart).eq (j,i,none,slot,ek,x)).1=(((u j) i).2 slot ek x).val)
    (v:TapeRow m) (st:TapeStage X M) (ok:v.ok) (sz:Coeffs v (a.lpWidth rows))
    (live:ProducedBy (fun y j=>(cart).play (C).positive sh y j) (v,some st)) :=
  let s:=a.lpWidth rows;let rate:=a.cartRate N M s
  (cart).kept_rates (C).positive v ((bank).kit M v.point) (a.publishedCart_rows p scr M v ok) ok s rate sz
    (a.true_cart_rates p scr M s v ok sz) sh u U V st live
#print axioms physical_gate_cost
#print axioms physical_kept_table
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
