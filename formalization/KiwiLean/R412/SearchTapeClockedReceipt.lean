import KiwiLean.R412.SearchTapeConcreteReport
import KiwiLean.R412.SearchTapePriceRowWidth
import KiwiLean.R412.SearchMetadataPublishedCart
/-! Bind the independently verified physical report to the identical saved
point-address book and actual retained-stage clock in the original computed
candidate. The genuine gate supplies the canonicality and finite word caps. -/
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

def ClockedReceipt (num:ℕ) (v:TapeRow m) (st:TapeStage X M):Prop:=
    let s:=a.lpWidth num
    let old:=a.oldBox (cart).xs.length (cart).names.length N M s
    let joint:=a.terminalJoint N M s old
    let next:=(dev).reportSheet M (C).l v st
    let t:=st.mean (C).positive (cart).eq ((cart).tag M)
    let target:=(MN).report TB (C).l ⟨v.point,some t,0⟩ t
    let score:=ReportPrice.score N M a.railBox a.scalarBox a.scalarBox (a.probeBox M s) a.rightCash
    let amp:=ReportPrice.amp a.scalarBox (C).l M
    let lg:=ReportPrice.long a.scalarBox ⟨amp.width,2⟩ ⟨(ReportPrice.peakRead (dev).es.length a.addressCash score.width).width,2⟩
      (ReportPrice.lip (C).l M) (dev).xs.length
    next.1.Reads (cart).eq (dev).edge target ∧
    next.2≤postBill (dev).xs.length (dev).es.length N M (C).l joint a.railBox a.scalarBox a.scalarBox (a.probeBox M s) a.scalarBox a.rightCash a.addressCash ∧
    (∀x y,(⟨joint.width+1,oldLookup (dev).xs.length a.addressCash⟩:QueryCap).Holds (next.1.distance (cart).eq x y)) ∧
    ReportPrice.SignalCaps next.1.signal (dev).edge (cart).eq score ⟨amp.width,2*amp.width+3⟩ ⟨lg.width,2*lg.width+3⟩
      (ReportPrice.bankScoreFee (dev).es.length (dev).xs.length a.addressCash) (ReportPrice.bankLengthFee (dev).es.length a.addressCash)
theorem receipt_on_same_clock (num:ℕ) (v:TapeRow m) (st:TapeStage X M) (ok:v.ok) (sz:Coeffs v (a.lpWidth num))
    (canonical:st.Canonical) (O:∀x y,(a.oldBox (cart).xs.length (cart).names.length N M (a.lpWidth num)).Holds
      (pageRead (cart).eq st.costs x y)): a.ClockedReceipt p scr num v st :=
  a.physical_postprocessing p scr M (C).l (a.lpWidth num) (C).positive v ok sz st canonical
    ((cart).tag M) (a.oldBox (cart).xs.length (cart).names.length N M (a.lpWidth num)) O
#print axioms receipt_on_same_clock
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
