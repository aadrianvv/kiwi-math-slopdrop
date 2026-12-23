import KiwiLean.R412.SearchMetadataOriginalPage
import KiwiLean.R412.SearchMetadataActualTests
import KiwiLean.R412.SearchMetadataMeterDraw
import KiwiLean.R412.SearchTerminalPageGuardRead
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

theorem originalReportGate {M sz:ℕ} (r:Report XX EE M a.w.numCols)
    (mask:r.S.forbidden=(a.w.renderMenu scr).forbidden) (rep:ReportStore XX EE)
    (eq:XX→XX→Bool×ℕ) (edge:EE→EE→Bool×ℕ)
    (rd:rep.Reads eq edge r)
    (rows:List (Fin ((CC).l+4)×SplitRows XX M)) (root:XX)
    (cmp:Fin ((CC).l+4)→Fin ((CC).l+4)→Bool×ℕ) (tag:Fin M×XX→Fin M×XX→Bool×ℕ)
    (sb:FinBook (Slots XX EE (CC).l M)) (draw:sb.Id→Word×ℕ) (grid:Word×ℕ)
    (σ:Slots XX EE (CC).l M→Fin sz) (G:value grid.1=sz)
    (Y:∀i,value (draw i).1=(Carrier.grid (DD).xs.equiv.symm (DD).es.equiv.symm σ (slotIndex (DD).xs (DD).es sb i)).val):
    let desk:=((PG).img.testDesk DD ((CC).l+1)).1
    let g:=pageGuard PG DD desk rep eq edge rows root cmp tag (fun i=>(slotOut (DD).xs (DD).es sb (PG).img.width i).1)
      (slotMeterDraw (DD).xs (DD).es sb (PG).img.width draw) grid
    g.1.1=((a.w.renderMenu scr).bins (TB) (CC).aux r (CC).l).permit (CC).l M sz ∧
    g.2.1=((a.w.renderMenu scr).bins (TB) (CC).aux r (CC).l).crowded (fun j i x=>(paintCell rows root cmp tag j i x).1) σ:=by
  let _ : DecidableEq (PG).I := inferInstanceAs (DecidableEq a.w.Label)
  let z:=((PG).img.testDesk DD ((CC).l+1)).1
  let w:=(PG).img.width
  have I:(fun i=>(slotOut (DD).xs (DD).es sb w i).1)=(slotIndex (DD).xs (DD).es sb : sb.Id→_) :=
    funext <| slotOut_val (DD).xs (DD).es sb w

  let e0 := (DD).es.equiv.symm (Classical.choice (inferInstance : Nonempty EE))
  let x0 := (DD).xs.equiv.symm (.inl a.o)
  have J:=a.original_constant_data p scr
  have M0:=a.original_list_data p scr
  let guarded:=(fun ix:sb.Id→Slots (DD).xs.Id (DD).es.Id (CC).l M=>
    pageGuard PG DD z rep eq edge rows root cmp tag ix (slotMeterDraw (DD).xs (DD).es sb w draw) grid)
  have changeIndex:=congrArg guarded I
  have B:=pageGuard_reads PG DD z rep eq edge rows root cmp tag (slotIndex (DD).xs (DD).es sb)
    (slotMeterDraw (DD).xs (DD).es sb w draw) grid (a.w.renderMenu scr) (TB) (CC).aux r σ rd
    (a.actual_test_rows p scr) (fun i=>(a.actual_test_name_width p scr i).1) (fun i=>(a.actual_test_name_width p scr i).2)
    (fun i=>(a.ordinal_bucket_core p scr i x0).1) (fun i=>(a.ordinal_bucket_core p scr i x0).2.1)
    (fun i x=>(a.ordinal_bucket_core p scr i x).2.2.1) (fun i=>(a.ordinal_bucket_core p scr i x0).2.2.2)
    (fun e x=>by rw [mask];exact (a.actual_ordinal_masks p scr e x).1) (fun x=>(a.actual_ordinal_masks p scr e0 x).2)
    J.1 J.2.1 J.2.2 M0.2.2.2.2.1.symm G Y
  exact ⟨(congrArg (fun z=>(z.1.1:Bool)) changeIndex).trans B.1,(congrArg (fun z=>(z.2.1:Bool)) changeIndex).trans B.2⟩
#print axioms originalReportGate
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
