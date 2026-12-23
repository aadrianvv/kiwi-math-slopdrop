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
local notation "dev" => a.publishedReport p scr

theorem reached_report (rows:List RawLine) (actual:linesView rows=namedView (C).problem (C).order)
    (cap rwid:ℕ) (nz:1≤rwid) (fits:∀v∈rows,v.cells.length≤cap ∧ v.Fits rwid)
    (sh:SupplySheet X a.z.2.key.Cells (outer m A) M N (C).l (C).steps (2*((C).l+4))) (u:(C).Tape)
    (U:∀j i z slot ek x,value (sh.clockWord (cart).eq (j,i,some z,slot,ek,x)).1=(((u.1 j) i).1 z slot ek x).val)
    (V:∀j i slot ek x,value (sh.clockWord (cart).eq (j,i,none,slot,ek,x)).1=(((u.1 j) i).2 slot ek x).val)
    (q:ActiveRecord (TapeStage X M) m) (live:((cart).attempt (C).positive (C).bits A rows sh).1=some (some q))
    (st:TapeStage X M) (kept:q.2=some st):
    let s:=a.lpWidth rows.length
    let old:=a.oldBox (cart).xs.length (cart).names.length N M s
    let joint:=a.terminalJoint N M s old
    let next:=(dev).reportSheet M (C).l q.1 st
    let t:=st.mean (C).positive (cart).eq ((cart).tag M)
    let target:=(C).chart.report (C).scales (C).l ⟨q.1.point,some t,0⟩ t
    let score:=ReportPrice.score N M a.railBox a.scalarBox a.scalarBox (a.probeBox M s) a.rightCash
    let amp:=ReportPrice.amp a.scalarBox (C).l M
    let lg:=ReportPrice.long a.scalarBox ⟨amp.width,2⟩ ⟨(ReportPrice.peakRead (dev).es.length a.addressCash score.width).width,2⟩
      (ReportPrice.lip (C).l M) (dev).xs.length
    next.1.Reads (cart).eq (dev).edge target ∧
    next.2≤postBill (dev).xs.length (dev).es.length N M (C).l joint a.railBox a.scalarBox a.scalarBox (a.probeBox M s) a.scalarBox a.rightCash a.addressCash ∧
    (∀x y,(⟨joint.width+1,oldLookup (dev).xs.length a.addressCash⟩:QueryCap).Holds (next.1.distance (cart).eq x y)) ∧
    ReportPrice.SignalCaps next.1.signal (dev).edge (cart).eq score ⟨amp.width,2*amp.width+3⟩ ⟨lg.width,2*lg.width+3⟩
      (ReportPrice.bankScoreFee (dev).es.length (dev).xs.length a.addressCash) (ReportPrice.bankLengthFee (dev).es.length a.addressCash):=by
  intro s old joint next t target score amp lg
  obtain ⟨ok,_,sz,fromRun⟩:=(a.physical_gate_cost p scr rows actual cap rwid nz fits sh u U V).2 q live
  have from':ProducedBy (fun y j=>(cart).play (C).positive sh y j) (q.1,some st):=by
    intro z ez;exact fromRun z (kept.trans ez)
  obtain ⟨canonical,O⟩:=a.physical_kept_table p scr rows.length sh u U V q.1 st ok sz from'
  have bank:=a.report_real_bank p scr M (C).l s q.1 ok sz st old O
  have FF:=a.report_real_fields p scr M s q.1 ok sz
  obtain ⟨raw,right,D,_,b,metric,_,_,_⟩:=FF
  let dirs:=a.terminalDirs M s
  have dd (i e x y):dirs.Holds ((dev).directionsAt M q.1 i e x y):=
    (dev).dir_caps M q.1 a.railBox a.scalarBox (a.probeBox M s) a.rightCash raw D right metric i e x y
  let w:=dirs.width+a.scalarBox.width;let price:=dirs.fee+a.scalarBox.fee
  have capD (i e x y):((dev).directionsAt M q.1 i e x y).1.width≤w ∧ ((dev).directionsAt M q.1 i e x y).2≤price:=
    ⟨(dd i e x y).2.1.trans (Nat.le_add_right ..),(dd i e x y).2.2.trans (Nat.le_add_right ..)⟩
  have rr:=a.publishedCart_rows p scr M q.1 ok
  have xl:(dev).xs.length=Fintype.card X:=rr.xs ▸ rr.card
  have read:=(dev).build_reads (C).scales (C).chart (a.publishedReport_fields p scr) M (C).l (C).positive q.1 ok st canonical
    ((cart).tag M) w price xl capD (b.2.1.trans (Nat.le_add_left ..)) (b.2.2.trans (Nat.le_add_left ..))
  exact ⟨read,bank⟩
#print axioms reached_report
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
