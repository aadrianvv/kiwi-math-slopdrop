import KiwiLean.R412.SearchTapeReachedBasis
import KiwiLean.R412.SearchTapePhysicalPostGame
import KiwiLean.R412.SearchTapeFeePortals
import KiwiLean.R412.SearchTapeChargedGateName

/-! Every cap here is proved for the actually retained point and
stage on the same flat coin record, even on a false host guess. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact ForestMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p s a.o List.mem_finRange)
local notation "P" => (a.expectedPage H s p)
local notation "M" => (4096*(C).j)
local notation "A" => (cutBound (C).N (Fintype.card (C).X))
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "S" => a.sweepSource

local notation "raw" => a.charge.1
local notation "sh" b => codeSheet C (P).img.points (books).es.data (List.ofFn b)

theorem trueGateFee (b:CoinField (C).words):
    ((cart).attempt (C).positive (C).bits A raw (sh b)).2≤a.chargedGate :=by
  obtain ⟨len,_,_,names,_,_⟩:=a.priceSizes p s
  obtain ⟨lev,_,_,bit,mass,cut,_,tries,_,yy⟩:=a.priceRegisters p s
  obtain ⟨rows,fit⟩:=a.trueSignedLines p s
  have E (i j:(C).X):((cart).eq i j).1=true↔i=j:=((P).img.pointWire_spec (P).keys i j).1
  have D (i j:(C).E):((dev).edge i j).1=true↔i=j:=((books).es.sameKey_spec (P).img.width i j).1
  obtain ⟨first,fresh,_,_⟩:=codeSheet_words C (P).img.points (books).es.data (P).keys.points.2 (books).es.total
    (listing_size _ (P).keys.points.2 (P).keys.points.1) (listing_size _ (books).es.total (books).es.unique) (cart).eq (dev).edge E D b
  have T:=(a.physical_gate_cost p s raw rows a.w.numCols a.rowW (Nat.le_add_right ..) fit
    (sh b) (a.expectedLottery p s b).1 first fresh).1
  simpa only [chargedGate,layerBudget,lev,bit,mass,cut,tries,yy,len,names,(a.priceWordLengths p s b).1] using T

theorem reachedFees (b:CoinField (C).words)
    (q:ActiveRecord (TapeStage (C).X M) (C).m) (live:((cart).attempt (C).positive (C).bits A raw (sh b)).1=some (some q))
    (st:TapeStage (C).X M) (kept:q.2=some st):
    let out:=(dev).reportSheet M (C).l q.1 st
    out.2≤a.saveFee ∧
    (∀x y,a.savedDist.Holds (out.1.distance (cart).eq x y)) ∧
    ReportPrice.SignalCaps out.1.signal (dev).edge (cart).eq a.savedScore
      ⟨a.savedAmp.width,2*a.savedAmp.width+3⟩ ⟨a.savedLong.width,2*a.savedLong.width+3⟩
      (ReportPrice.bankScoreFee (S).edges a.m a.addressCash) (ReportPrice.bankLengthFee (S).edges a.addressCash):=by
  obtain ⟨len,xs,_,names,es,_⟩:=a.priceSizes p s
  obtain ⟨lev,paint,_,_,mass,_,_,_,_,yy⟩:=a.priceRegisters p s
  obtain ⟨rows,fit⟩:=a.trueSignedLines p s
  have E (i j:(C).X):((cart).eq i j).1=true↔i=j:=((P).img.pointWire_spec (P).keys i j).1
  have D (i j:(C).E):((dev).edge i j).1=true↔i=j:=((books).es.sameKey_spec (P).img.width i j).1
  obtain ⟨first,fresh,_,_⟩:=codeSheet_words C (P).img.points (books).es.data (P).keys.points.2 (books).es.total
    (listing_size _ (P).keys.points.2 (P).keys.points.1) (listing_size _ (books).es.total (books).es.unique) (cart).eq (dev).edge E D b
  have T:=(a.reached_report p s raw rows a.w.numCols a.rowW (Nat.le_add_right ..) fit
    (sh b) (a.expectedLottery p s b).1 first fresh q live st kept).2
  simpa only [saveFee,savedDist,savedJoint,savedOld,savedScore,sourcePart,savedAmp,savedLong,
    lev,paint,mass,yy,len,xs,names,es] using T
#print axioms trueGateFee
#print axioms reachedFees
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
