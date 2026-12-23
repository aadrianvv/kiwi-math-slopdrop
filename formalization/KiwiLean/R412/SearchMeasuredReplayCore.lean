import KiwiLean.R412.SearchMetadataProofApplication
import KiwiLean.R412.SearchTapeFundedRawPage
import KiwiLean.R412.SearchTapeSendContract
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p s a.o List.mem_finRange)
local notation "P" => (a.expectedPage H s p)
local notation "M" => (4096*(C).j)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "m" => a.w.numCols
local notation "Nn" => Shape.PreparedRow.levelCount (b:=a.z.2.key) («X»:=Fin a.n)
local notation "A" => cutBound Nn (@Fintype.card X (C).xFin)
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "S" => a.sweepSource

local notation "raw" => a.charge.1
attribute [local irreducible] Shape.PreparedRow.printedMatrix Shape.PreparedRow.listing Shape.PreparedRow.rawTables
  Shape.rowSteps Shape.ruledAt Shape.siteAt Fintype.card codeSheet Snapshot.ordinals cutBound outer
local notation "sh" b => a.boundSheet p s b

attribute [local irreducible] publishedCart publishedReport senderForCode namedAttempt
/- Literal specialization without repeatedly elaborating its large dependent carrier. -/
set_option linter.defProp false in
def replayFundedCore (placed:placementBook H a.z.2.key=some p)(bits:Word)(b:CoinField (C).words)(J:ℕ)
    (send:a.KeptSendFee p s placed bits b J) :=
  let _code:=C
  let _clock:=cart
  let _report:=dev
  let _points:=(P).img.points
  let _es:=(books).es.data
  let _word:=List.ofFn b
  let _raw:=raw
  let _receiver:=a.senderForCode p s placed bits _word
  let _g:=a.chargedGate
  let _r:=a.saveFee
  let _z:=a.savedPaintFee
  let _fund:=a.fundedRawPage p s b
  let _invoke:=@paidCodeWork (Fin a.n) V E H
  metadataApp% _invoke [_code,_clock,_report,_points,_es,_word,_raw,_receiver,_g,_r,_z,J,_fund,send]
#print axioms replayFundedCore
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
