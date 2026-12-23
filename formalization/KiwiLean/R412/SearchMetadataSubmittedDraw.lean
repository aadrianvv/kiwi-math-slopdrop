import KiwiLean.R412.SearchMetadataOriginalPage
import KiwiLean.R412.SearchMetadataSlotRank
import KiwiLean.R412.SearchMetadataMeterDraw
import KiwiLean.R412.SearchTapeExpectedPacket
import KiwiLean.R412.SearchTapeReportPorts
import KiwiLean.R412.SearchMetadataPublishedCart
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


local notation "MM" => 4096*(CC).j
local notation "CW" => (a.publishedCart p scr MM)
local notation "DV" => (a.publishedReport p scr)
local notation "SB" => (slotBook (DD).xs (DD).es (CC).l MM (PG).img.width).1
def submittedDraw (b:CoinField (CC).words) :=
  let sh:=codeSheet CC (PG).img.points (DD).es.data (List.ofFn b)
  readSlotDraw SB (CW).eq (DV).edge (PG).img.width (CC).w sh
def submittedGrid := cloneWord (a.expectedPage H scr p).regs.gridAlphabet
theorem submittedGrid_value (placed:placementBook H a.z.2.key=some p):
    value (a.submittedGrid p scr).1=2^(CC).w:=
  (congrArg value (cloneWord_val _).1).trans (a.expectedRegisters p scr placed).grid
theorem submittedDraw_value (b:CoinField (CC).words) (i:(SB).Id):
    value (a.submittedDraw p scr b i).1=
      (Carrier.grid (DD).xs.equiv.symm (DD).es.equiv.symm ((a.expectedLottery p scr b).2.2)
        (slotIndex (DD).xs (DD).es SB i)).val:=by
  let sh:=codeSheet CC (PG).img.points (DD).es.data (List.ofFn b)
  let σ:Slots XX EE (CC).l MM→Fin (2^(CC).w):=(a.expectedLottery p scr b).2.2
  have EM (x y:XX):((CW).eq x y).1=true↔x=y:=((PG).img.pointWire_spec (PG).keys x y).1
  have EE0 (e f:EE):((DV).edge e f).1=true↔e=f:=((DD).es.sameKey_spec (PG).img.width e f).1
  have R:=codeSheet_words CC (PG).img.points (DD).es.data (PG).keys.points.2 (DD).es.total
    (listing_size _ (PG).keys.points.2 (PG).keys.points.1) (listing_size _ (DD).es.total (DD).es.unique)
    (CW).eq (DV).edge EM EE0 b
  let f:=Carrier.slot (l:=(CC).l) (M:=MM) (DD).xs.equiv.symm (DD).es.equiv.symm
  change value (sh.slotWord (CW).eq (DV).edge (CC).w ((SB).fetch (PG).img.width i).1).1=
    (σ (f.symm (f ((SB).equiv i)))).val
  rw [((SB).fetch_spec ..).1,Equiv.symm_apply_apply]
  exact R.2.2.2 _
#print axioms submittedGrid_value
#print axioms submittedDraw_value
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
