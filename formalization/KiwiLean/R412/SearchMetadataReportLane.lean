import KiwiLean.R412.SearchMetadataOriginalPage
import KiwiLean.R412.SearchMetadataActualTests
import KiwiLean.R412.SearchMetadataMeterDraw
import KiwiLean.R412.SearchMetadataPhysicalFinish
import KiwiLean.R412.SearchMetadataPhysicalNames
import KiwiLean.R412.SearchTerminalPageOrderRead
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 450000
set_option quotPrecheck false
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact Perturbation Perturbation.Exact ForestMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
local notation "CC" => a.w.toCode p scr a.o List.mem_finRange
local notation "PG" => a.originalPage p scr
local notation "DD" => ((PG).img.ordinals (PG).keys).1
local notation "XX" => a.z.2.key.Points (X:=Fin a.n)
local notation "EE" => a.z.2.key.Cells
local notation "BB" => verifierBooks p
local notation "TB" => a.w.rawTables a.z.2.key.standardWords (Route.candidates a.z.2.key.RawRays)
  a.o (a.w.listing a.z.2.key.standardPrint List.mem_finRange).column.toEmbedding
attribute [local irreducible] Shape.rowSteps Shape.ruledAt Shape.siteAt Shape.PreparedRow.numCols Fintype.card

local notation "HORD" => Carrier.blueprint (DD).xs.equiv.symm (DD).es.equiv.symm (BB).gaps.equiv.symm (BB).fresh.equiv.symm (CC).print
local notation "ARR" => (setupFinish BB (DD).xs (DD).es (PG).img.width (PG).img.rulers (PG).img.sockets (PG).origin).1
theorem originalReportLane {M sz:ℕ} (r:Report XX EE M a.w.numCols)
    (mask:r.S.forbidden=(a.w.renderMenu scr).forbidden) (rep:ReportStore XX EE)
    (eq:XX→XX→Bool×ℕ) (edge:EE→EE→Bool×ℕ)
    (rd:rep.Reads eq edge r)
    (rows:List (Fin ((CC).l+4)×SplitRows XX M)) (root:XX)
    (cmp:Fin ((CC).l+4)→Fin ((CC).l+4)→Bool×ℕ) (tag:Fin M×XX→Fin M×XX→Bool×ℕ)
    (sb:FinBook (Slots XX EE (CC).l M)) (draw:sb.Id→Word×ℕ) (grid:Word×ℕ)
    (σ:Slots XX EE (CC).l M→Fin sz) (G:value grid.1=sz)
    (Y:∀i,value (draw i).1=(Carrier.grid (DD).xs.equiv.symm (DD).es.equiv.symm σ (slotIndex (DD).xs (DD).es sb i)).val):
    let s:Accepted XX EE M (CC).m (CC).l sz:=⟨r,fun j i x=>(paintCell rows root cmp tag j i x).1,σ⟩
    ∀i,(pageOrder PG DD ((PG).img.ordinalForms DD).1 rep eq edge ARR rows root cmp tag
      (fun i=>(slotOut (DD).xs (DD).es sb (PG).img.width i).1) (slotMeterDraw (DD).xs (DD).es sb (PG).img.width draw)
      grid (physicalRange (DD).xs.data.length).1 (PG).tile.picks i).1=
      Carrier.orders HORD (Carrier.accepted (DD).xs.equiv.symm (DD).es.equiv.symm s)
        ((TB).vertices.map (DD).xs.equiv.symm) (10*(TB).b^2*r.S.amp*(ampScale (a.w.renderMenu scr).Δ M)) i:=by
  let w:=(PG).img.width
  have I:(fun i=>(slotOut (DD).xs (DD).es sb w i).1)=(slotIndex (DD).xs (DD).es sb : sb.Id→_) :=
    funext <| slotOut_val (DD).xs (DD).es sb w
  have J:=a.original_constant_data p scr;have L:=a.original_list_data p scr
  have V:(physicalRange (DD).xs.data.length).1=(TB).vertices.map (DD).xs.equiv.symm :=
    ((DD).xs.physical_names).trans (congrArg (List.map (DD).xs.equiv.symm) L.1.symm)
  have B:((PG).img.ordinalForms DD).1=panelTable (rebaseScript (DD).es scr):=
    writePanel_exact (DD).es scr w
  have rowsRead (i:(DD).es.Id):=physicalEdges a.w p scr a.o List.mem_finRange (DD).xs (DD).es w w i
  have D:=pageOrder_reads PG DD ((PG).img.ordinalForms DD).1 rep eq edge ARR rows root cmp tag (slotIndex (DD).xs (DD).es sb)
    (slotMeterDraw (DD).xs (DD).es sb w draw) grid (physicalRange (DD).xs.data.length).1 (PG).tile.picks
    r σ HORD (TB).b (a.w.renderMenu scr).Δ rd B (funext fun i=>(a.actual_plan_name p scr i).symm)
    (fun e x=>(a.original_plan_data p scr e x x).1) (fun e x=>by rw [mask];exact (a.actual_ordinal_masks p scr e x).1)
    G Y L.2.2.1 (fun i=>congrArg EdgeCell.left (rowsRead i)) (fun i=>congrArg EdgeCell.right (rowsRead i))
    (fun i=>congrArg EdgeCell.closed (rowsRead i))
    (fun x y=>(a.original_plan_data p scr ((DD).es.equiv.symm (Classical.choice (inferInstance : Nonempty EE))) x y).2)
    J.1 J.2.1
  let s:Accepted XX EE M (CC).m (CC).l sz:=⟨r,fun j i x=>(paintCell rows root cmp tag j i x).1,σ⟩
  let A:=Carrier.accepted (DD).xs.equiv.symm (DD).es.equiv.symm s
  let κ:=10*(TB).b^2*r.S.amp*(ampScale (a.w.renderMenu scr).Δ M)
  intro _ i
  have U:=congrArg (fun ix:sb.Id→Slots (DD).xs.Id (DD).es.Id (CC).l M=>
    (pageOrder PG DD ((PG).img.ordinalForms DD).1 rep eq edge ARR rows root cmp tag ix
      (slotMeterDraw (DD).xs (DD).es sb w draw) grid (physicalRange (DD).xs.data.length).1 (PG).tile.picks i).1) I
  exact U.trans ((D i).trans (congrArg (fun l:List (DD).xs.Id=>Carrier.orders HORD A l κ i) V))
#print axioms originalReportLane
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
