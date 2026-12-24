import KiwiLean.R412.SearchTapeVerifiedReport
import KiwiLean.R412.SearchTapePhysicalReport
import KiwiLean.R412.SearchTapePhysicalReportFees
/-! Read back and account for a concrete emitted report, using only
canonicality of the actual retained table and the bound on its stored words.
The gate supplies both facts on each complete-tape execution. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact Perturbation.Exact ForestMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p scr a.o List.mem_finRange)
local notation "m" => a.w.numCols
local notation "N" => Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "TB" => a.w.rawTables a.z.2.key.standardWords (Route.candidates a.z.2.key.RawRays) a.o
  (a.w.listing a.z.2.key.standardPrint List.mem_finRange).column.toEmbedding
local notation "MN" => a.w.renderMenu scr
attribute [local irreducible] Shape.rowSteps Shape.ruledAt Shape.siteAt Shape.PreparedRow.rawTables Shape.PreparedRow.renderMenu Shape.PreparedRow.listing
local notation "dev" => a.publishedReport p scr

theorem physical_postprocessing (M l s:ℕ) (pos:0<M) (v:TapeRow m) (ok:v.ok) (sz:Coeffs v s)
    (st:TapeStage X M) (canonical:st.Canonical) (tag:Fin M×X→Fin M×X→Bool×ℕ) (old:QueryCap)
    (O:∀x y,old.Holds (pageRead (dev).eq st.costs x y)):
    let joint:=a.terminalJoint N M s old
    let next:=(dev).reportSheet M l v st
    let t:=st.mean pos (dev).eq tag
    let target:=(MN).report TB l ⟨v.point,some t,0⟩ t
    let score:=ReportPrice.score N M a.railBox a.scalarBox a.scalarBox (a.probeBox M s) a.rightCash
    let amp:=ReportPrice.amp a.scalarBox l M
    let lg:=ReportPrice.long a.scalarBox ⟨amp.width,2⟩ ⟨(ReportPrice.peakRead (dev).es.length a.addressCash score.width).width,2⟩
      (ReportPrice.lip l M) (dev).xs.length
    next.1.Reads (dev).eq (dev).edge target ∧
    next.2≤postBill (dev).xs.length (dev).es.length N M l joint a.railBox a.scalarBox a.scalarBox (a.probeBox M s) a.scalarBox a.rightCash a.addressCash ∧
    (∀x y,(⟨joint.width+1,oldLookup (dev).xs.length a.addressCash⟩:QueryCap).Holds (next.1.distance (dev).eq x y)) ∧
    ReportPrice.SignalCaps next.1.signal (dev).edge (dev).eq score ⟨amp.width,2*amp.width+3⟩ ⟨lg.width,2*lg.width+3⟩
      (ReportPrice.bankScoreFee (dev).es.length (dev).xs.length a.addressCash) (ReportPrice.bankLengthFee (dev).es.length a.addressCash):=by
  intro joint next t target score amp lg
  have bank:=a.report_real_bank p scr M l s v ok sz st old O
  have FF:=a.report_real_fields p scr M s v ok sz
  obtain ⟨raw,right,D,_,b,metric,_,_,_⟩:=FF
  have xl:(dev).xs.length=Fintype.card X:=listing_size (a.currentImage p scr).1.points
    (a.pageKeys p scr).points.2 (a.pageKeys p scr).points.1
  have read:=(dev).values_from_paid_rails TB MN (a.publishedReport_fields p scr)
    M l pos v ok st canonical tag xl a.railBox a.scalarBox (a.probeBox M s) a.scalarBox
    a.rightCash raw D right metric b
  exact ⟨read,bank⟩
#print axioms physical_postprocessing
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
