import KiwiLean.R412.SearchMetadataWireSizes
import KiwiLean.R412.SearchMetadataSubmittedReports
import KiwiLean.R412.SearchTapeExpectedReceipt
import KiwiLean.R412.SearchTerminalPageJoin
import KiwiLean.R412.SearchTerminalExtraRead
/-! Join the actual geometry, gate and proposed edges on a real host-admitted
source, for every input tape, measured rows and LP state. No expected
winning LP, geometry check or external score is an assumption. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 260000
set_option quotPrecheck false
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact ForestMeter
/- The source dimension is an unevaluated cardinal of the full LP alphabet. -/
attribute [local irreducible] Fintype.card Shape.PreparedRow.numCols
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
local notation "C" => a.w.toCode p s a.o List.mem_finRange
local notation "PG" => a.originalPage p s
local notation "D" => ((PG).img.ordinals (PG).keys).1
local notation "VB" => verifierBooks p
local notation "M" => 4096*(C).j
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "u" => (PG).img.width
local notation "ARR" => (setupFinish VB (D).xs (D).es u (PG).img.rulers (PG).img.sockets (PG).origin).1
local notation "SB" => (slotBook (D).xs (D).es (C).l M u).1

local notation "XX" => a.z.2.key.Points (X:=Fin a.n)
local notation "EE" => a.z.2.key.Cells
def literalTerminal (bits:Word) (b:CoinField (C).words) (q:ReportStore XX EE)
    (rows:List (Fin ((C).l+4)×SplitRows XX M)):=
  pageTerminal PG D q (cart).eq (dev).edge ARR rows (cart).root ordinalTest ((cart).tag M) SB
    (a.submittedDraw p s b) (a.submittedGrid p s) bits
attribute [local irreducible] Shape.rowSteps Shape.ruledAt Shape.siteAt
theorem submittedPageJoin (placed:placementBook H a.z.2.key=some p) (bits:Word) (b:CoinField (C).words)
    (r:Report XX EE M a.w.numCols) (mask:r.S.forbidden=(a.w.renderMenu s).forbidden) (q:ReportStore XX EE)
    (rd:q.Reads (cart).eq (dev).edge r)
    (rows:List (Fin ((C).l+4)×SplitRows XX M)):
    offerView a.n (a.literalTerminal p s bits b q rows).1=
      mapPublic ((C).namedBox (a.resultVertices p s) (a.resultPieces p))
        ((C).print.finalAnswer (C).chart (C).scales (C).aux (C).diagram (C).vertex (flatAdj bits) (C).includeV
          (some r) (some (fun j i x=>(paintCell rows (cart).root ordinalTest ((cart).tag M) j i x).1))
          (a.expectedLottery p s b).2.2):=by
  let σ:=(a.expectedLottery p s b).2.2
  have E (i:(D).es.Id):=physicalEdges a.w p s a.o List.mem_finRange (D).xs (D).es u u i
  have G (i:(VB).gaps.Id):=physicalGaps a.w p s a.o List.mem_finRange (D).xs (D).es u u i
  have V (i:(VB).verts.Id):=(physicalNodes a.w p s a.o List.mem_finRange (D).xs (D).es u u i a.o).1
  have U (v:Fin a.n):((ARR).input.atId u v).1=((D).xs.equiv.symm.sumCongr (VB).fresh.equiv.symm) ((C).includeV v):=
    (tabDense_read _ u ((VB).sourceAt (D).xs u) u v).trans (((VB).sourceAt_read (D).xs u v).1)
  have L:=a.original_list_data p s
  have X:0<(D).xs.data.length:=by
    rw [(a.metadata_live_sizes p s).1]
    exact (by decide:0<2).trans_le (a.two.trans a.sizes.1)
  let e:=(D).es.equiv.symm (Classical.choice (inferInstance : Nonempty a.z.2.key.Cells))
  have J:=pageTerminal_join (z:=a.z) (scr:=s) («M» := M) (f:=(VB).gaps.data.length) (y:=(VB).verts.data.length)
    (t:=(VB).fresh.data.length) (k:=2^(C).w) (m:=a.w.numCols) (F:=p.split.Gap) (Y:=p.Y) (Z:=p.Fresh)
    («L» :=a.z.2.key.RawRays) PG D q (cart).eq (dev).edge ARR rows (cart).root ordinalTest ((cart).tag M) SB
    (a.submittedDraw p s b) (a.submittedGrid p s) bits (flatAdj bits) rfl
    (VB).gaps.equiv.symm (VB).verts.equiv.symm (VB).fresh.equiv.symm (C).print (C).chart (C).scales (C).aux r σ
    (C).diagram (C).vertex (C).includeV L.2.2.2.1 L.2.1
    (fun i=>congrArg EdgeCell.piece (E i)) (fun i=>congrArg EdgeCell.closed (E i))
    (fun i=>congrArg GapCell.src (G i)) (fun i=>congrArg GapCell.dst (G i))
    (physicalTurn a.w p s a.o List.mem_finRange (D).xs (D).es u u) V U
    (pageExtra_read PG (C).aux L.2.2.2.2.2.1 L.2.2.2.2.2.2 (C).chart.extras L.2.2.2.2.1.symm)
    (fun x z=>(a.original_plan_data p s e x z).2) X (a.submittedGate p s placed b r mask q rd rows)
    (a.submittedLane p s placed b r mask q rd rows)
  exact J
#print axioms submittedPageJoin
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
