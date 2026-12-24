import KiwiLean.R412.SearchTerminalDynamicBudget
import KiwiLean.R412.SearchTapeReachedDimensions
import KiwiLean.R412.SearchMetadataSubmittedDraw
import KiwiLean.R412.SearchMetadataWireSizes

/-! The dynamic budget is instantiated on the exact retained LP record
and successfully generated finite paint table. This is the final dynamic
input envelope to the real page-terminal verifier. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 450000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact Perturbation ForestMeter ReportPrice
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
local notation "C" => a.w.toCode p s a.o List.mem_finRange
local notation "OP" => a.originalPage p s
local notation "PG" => a.expectedPage H s p
local notation "D" => ((OP).img.ordinals (OP).keys).1
local notation "M" => 4096*(C).j
local notation "A" => cutBound (C).N (Fintype.card (C).X)
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "S" => a.sweepSource
local notation "SB" => (slotBook (D).xs (D).es (C).l M (OP).img.width).1
local notation "sh" b => codeSheet C (PG).img.points ((PG).img.ordinals (PG).keys).1.es.data (List.ofFn b)

theorem terminal_caps_of_fields (b:CoinField (C).words)
    (rep:ReportStore (C).X (C).E)
    (rows:List (Fin ((C).l+4)×SplitRows (C).X M))
    (D0:∀x y,a.savedDist.Holds (rep.distance (cart).eq x y))
    (S0:ReportPrice.SignalCaps rep.signal (dev).edge (cart).eq a.savedScore
      ⟨a.savedAmp.width,2*a.savedAmp.width+3⟩ ⟨a.savedLong.width,2*a.savedLong.width+3⟩
      (bankScoreFee (S).edges a.m a.addressCash) (bankLengthFee (S).edges a.addressCash))
    (L:rows.length=(C).l+4) (Names:∀i∈rows,i.2.names.length≤M*a.m ∧ i.2.pads.length≤a.m)
    (tagFee:∀x y,((cart).tag M x y).2≤a.colourKeyFee)
    (ADraw:∀z,((sh b).slotWord (cart).eq (dev).edge (C).w z).1.length≤(C).w ∧
      ((sh b).slotWord (cart).eq (dev).edge (C).w z).2≤a.sharedReadFee):
    let W:=a.terminalDynW
    let T:=a.terminalDynT
    PaidBound W T rep.ordinalAmp ∧ PaidBound W T rep.ordinalLong ∧
    (∀ e,PaidBound W T (rep.ordinalLength (D).es (OP).img.width (dev).edge e)) ∧
    (∀ e x,PaidBound W T (rep.ordinalScore (D).xs (D).es (OP).img.width (cart).eq (dev).edge e x)) ∧
    (∀ x y,PaidBound W T (rep.ordinalDist (D).xs (OP).img.width (cart).eq x y)) ∧
    (∀ j i x,(ordinalPaint (D).xs (OP).img.width rows (cart).root ordinalTest ((cart).tag M) j i x).2≤T) ∧
    (∀ j,(a.submittedDraw p s b j).1.length≤(C).w ∧
      (slotMeterDraw (D).xs (D).es SB (OP).img.width (a.submittedDraw p s b) j).2≤T) := by
  dsimp only
  let d:=D
  have B:=a.metadata_live_sizes p s
  have Esize:d.es.data.length=(S).edges:=(a.priceSizes p s).2.2.2.2.2
  have Xsize:d.xs.data.length=a.m:=B.1
  have Wsize:(OP).img.width=a.d:=B.2.2.2.1
  have K:=terminal_report_bounds d.xs d.es (OP).img.width rep (cart).eq (dev).edge
    a.savedDist a.savedScore ⟨a.savedAmp.width,2*a.savedAmp.width+3⟩ ⟨a.savedLong.width,2*a.savedLong.width+3⟩
    (bankScoreFee (S).edges a.m a.addressCash) (bankLengthFee (S).edges a.addressCash) D0 S0
  dsimp only at K
  have T0:a.terminalReportFee≤a.terminalDynT:=by dsimp only [terminalDynT];omega
  have T1:a.terminalPaintFee≤a.terminalDynT:=by dsimp only [terminalDynT];omega
  have T2:a.terminalDrawFee≤a.terminalDynT:=by dsimp only [terminalDynT];omega
  have T0' : 2*ordinalFetchFee d.xs.data.length (OP).img.width+ordinalFetchFee d.es.data.length (OP).img.width+
      a.savedDist.fee+bankScoreFee (S).edges a.m a.addressCash+bankLengthFee (S).edges a.addressCash+
      (2*a.savedAmp.width+3)+(2*a.savedLong.width+3)+
      invBill a.savedDist.width+invBill (a.savedScore.width+1)+invBill a.savedAmp.width+invBill a.savedLong.width+12≤a.terminalDynT := by
    rw [Esize,Xsize,Wsize]
    exact T0
  refine ⟨bound_weaken K.1 le_rfl T0',bound_weaken K.2.1 le_rfl T0',
    fun e=>bound_weaken (K.2.2.1 e) le_rfl T0',
    fun e x=>bound_weaken (K.2.2.2.1 e x) le_rfl T0',
    fun x y=>bound_weaken (K.2.2.2.2 x y) le_rfl T0',?_,?_⟩
  · intro j i x
    have F:=ordinalPaint_fee d.xs (OP).img.width rows (cart).root ordinalTest ((cart).tag M) j i x _ 
      (fun y=>paintCell_uniform_fee rows (cart).root ordinalTest ((cart).tag M) ((C).l+4) (M*a.m)
        (2*((C).l+4)+2) a.colourKeyFee L.le (fun r hr=>(Names r hr).1)
        ordinalTest_work tagFee j i y)
    obtain ⟨_,pl,_,_,pm,_,_,_,_,_⟩:=a.priceRegisters p s
    apply F.trans
    have est:ordinalFetchFee d.xs.data.length (OP).img.width+
      (1+((C).l+4)*(2*((C).l+4)+2+3)+(1+(M*a.m)*(a.colourKeyFee+3))+3)+
      ordinalLocateFee d.xs.data.length (OP).img.width+3≤a.terminalDynT:=by
      rw [Xsize,Wsize,←pl,←pm]
      exact T1
    exact est
  · intro j
    have F:=terminal_draw_bounds d.xs d.es SB (cart).eq (dev).edge (OP).img.width (C).w (sh b)
      a.sharedReadFee ADraw j
    have sbLen:(SB).data.length=a.slotCells:=by
      rw [(slotBook_spec ..).2.1,Xsize,Esize]
      obtain ⟨_,pl,_,_,pm,_,_,_,_,_⟩:=a.priceRegisters p s
      rw [←pl,←pm]
    dsimp only at F
    have bound:ordinalFetchFee (SB).data.length (OP).img.width+a.sharedReadFee+3+
      (d.xs.data.length+2)*slotMapTime (SB).data.length d.es.data.length d.xs.data.length (OP).img.width+3≤a.terminalDynT:=by
      rw [sbLen,Xsize,Esize,Wsize]
      exact T2
    exact ⟨F.1,F.2.trans bound⟩

#print axioms terminal_caps_of_fields
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
