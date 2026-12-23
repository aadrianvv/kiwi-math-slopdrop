import KiwiLean.R412.SearchMetadataSubmittedDraw
import KiwiLean.R412.SearchMetadataOriginalLane
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 175000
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
local notation "CW" => a.publishedCart p scr MM
local notation "DV" => a.publishedReport p scr
local notation "SB" => (slotBook (DD).xs (DD).es (CC).l MM (PG).img.width).1
local notation "HORD" => Carrier.blueprint (DD).xs.equiv.symm (DD).es.equiv.symm (BB).gaps.equiv.symm (BB).fresh.equiv.symm (CC).print
local notation "ARR" => (setupFinish BB (DD).xs (DD).es (PG).img.width (PG).img.rulers (PG).img.sockets (PG).origin).1
variable (placed:placementBook H a.z.2.key=some p) (b:CoinField (CC).words)
    (y:Point (CC).m) (st:Stage XX MM) (rep:ReportStore XX EE)
    (rd:rep.Reads (CW).eq (DV).edge ((CC).chart.report (CC).scales (CC).l ⟨y,some st,0⟩ st))
    (rows:List (Fin ((CC).l+4)×SplitRows XX MM))
local notation "rr" => (CC).chart.report (CC).scales (CC).l ⟨y,some st,0⟩ st
local notation "σ₀" => (a.expectedLottery p scr b).2.2
local notation "index₀" => fun i=>(slotOut (DD).xs (DD).es SB (PG).img.width i).1
local notation "draw₀" => slotMeterDraw (DD).xs (DD).es SB (PG).img.width (a.submittedDraw p scr b)
/- The original theorem already declares every input and output on the real page.
Specialize its checked proposition without elaborating a duplicate giant page expression. -/
def submittedLane :=
  a.originalLaneReads p scr (M:=MM) (sz:=2^(CC).w) y st rep (CW).eq (DV).edge rd rows (CW).root ordinalTest ((CW).tag MM) SB
    (a.submittedDraw p scr b) (a.submittedGrid p scr) σ₀ (a.submittedGrid_value p scr placed) (a.submittedDraw_value p scr b)
#print axioms submittedLane
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
