import KiwiLean.R412.SearchMetadataSubmittedDraw
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork Adaptive Perturbation Perturbation.Exact Bump.Exact
/-- The probability transport for exactly the grid and draws present on a physical page.
The finite alphabet itself, not just its cardinality, indexes every equality. -/
structure SlotAgreement {X E:Type} [DecidableEq X] [DecidableEq E] (xs:FinBook X) (es:FinBook E)
    {l M sz:ℕ} (sb:FinBook (Slots X E l M)) (draw:sb.Id→Word×ℕ) (grid:Word×ℕ) where
  shift : Slots X E l M→Fin sz
  width : value grid.1=sz
  reads : ∀i,value (draw i).1=(Carrier.grid xs.equiv.symm es.equiv.symm shift (slotIndex xs es sb i)).val
theorem SlotAgreement.close {X E:Type} [DecidableEq X] [DecidableEq E] {xs:FinBook X} {es:FinBook E}
    {l M sz:ℕ} {sb:FinBook (Slots X E l M)} {draw:sb.Id→Word×ℕ} {grid:Word×ℕ}
    (a:SlotAgreement (sz:=sz) xs es sb draw grid) {P:(Slots X E l M→Fin sz)→Prop}
    (rule:∀σ,value grid.1=sz→(∀i,value (draw i).1=(Carrier.grid xs.equiv.symm es.equiv.symm σ (slotIndex xs es sb i)).val)→P σ):
    P a.shift:=rule a.shift a.width a.reads
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 400000
set_option quotPrecheck false
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact Perturbation Perturbation.Exact ForestMeter
/- The source dimension is an unevaluated cardinal of the full LP alphabet. -/
attribute [local irreducible] Fintype.card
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
def genuineSlots (placed:placementBook H a.z.2.key=some p) (b:CoinField (CC).words) :
    SlotAgreement (sz:=2^(CC).w) (DD).xs (DD).es SB (a.submittedDraw p scr b) (a.submittedGrid p scr) where
  shift := (a.expectedLottery p scr b).2.2
  width := a.submittedGrid_value p scr placed
  reads i := by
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
#print axioms genuineSlots
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
