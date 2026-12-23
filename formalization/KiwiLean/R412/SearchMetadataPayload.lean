import KiwiLean.R412.SearchMetadataHeaderBinding
import KiwiLean.R412.SearchMetadataPayloadCore
import KiwiLean.R412.SearchMetadataSnapshotBudget
import KiwiLean.R412.SearchMetadataNamedKeys
/-! Final non-LP per-accepted-record packet for the physical program
emitter. Selecting a fixed host tile and copying the variable input
header both have genuine fees; all later callbacks read the stored
snapshot rather than looking at a successful embedding. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] (H:Diagram V E)
    (scr:a.z.2.key.Script)
def payloadAllowance:=1+Fintype.card (ShelfKey h)*(a.keyTariff+5)+4+
    a.snapshotAllowance+a.preflightHead.2+11
theorem payloadFor_fee : (a.payloadFor H scr).2≤a.payloadAllowance := by
  let q:=fetchTile H (⟨a.z.2.key,scr⟩:ShelfKey h) a.keyTariff
  have A:q.2≤1+Fintype.card (ShelfKey h)*(a.keyTariff+5)+4:=(fetchTile_actual H _ _).2
  change (match q.1 with | none=>(none,q.2+3) | some x=>let s:=a.withTile H scr x;(some s.1,q.2+s.2+5)).2≤_
  cases E:q.1 with
  | none=>change q.2+3≤_;unfold payloadAllowance;omega
  | some t=>
    have F:=a.image_priced t.place scr
    change q.2+((a.currentImage t.place scr).2+a.preflightHead.2+6)+5≤_
    unfold payloadAllowance;omega
theorem payloadAllowance_growth : Grow (fun a:PriceCase h k=>a.payloadAllowance) := by
  have G:=@growD h k;have I:=@growsImage h k
  have J:Grow (fun a:PriceCase h k=>a.preflightHead.2):=preflightHead_growth.mono (fun _=>Nat.le_add_left ..)
  let c:Growing (srcSize h k):=⟨fun _=>Fintype.card (ShelfKey h),VisitGrowth.const _⟩
  exact (1+c*((c+growthOf G+3)+5)+4+growthOf I+growthOf J+11).bound
theorem all_payloads_priced (h k:ℕ):∃j,∀(a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E]
    (H:Diagram V E) (scr:a.z.2.key.Script),(a.payloadFor H scr).2≤(a.n+2)^j := by
  obtain ⟨j,J⟩:=@payloadAllowance_growth h k
  exact ⟨j,fun a _ _ _ _ H scr=>(a.payloadFor_fee H scr).trans (J a)⟩
#print axioms payloadFor_fee
#print axioms all_payloads_priced
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
