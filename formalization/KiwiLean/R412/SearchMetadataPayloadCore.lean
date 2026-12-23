import KiwiLean.R412.SearchMetadataReadHeader
import KiwiLean.R412.SearchMetadataHostShelf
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
structure Payload where
  tile:HostTile H (⟨a.z.2.key,scr⟩:ShelfKey h)
  img:Snapshot a.z.2.key a.w.Label a.w.Column tile.place scr a.n
  head:Headers
  keys:img.Keys
/-- Fixed host keys are a pre-input finite alphabet. The original source
width is also included in the conservative key-copy budget. -/
def keyTariff:=Fintype.card (ShelfKey h)+a.d+3
def withTile (t:HostTile H (⟨a.z.2.key,scr⟩:ShelfKey h)): Payload a H scr×ℕ :=
  let core:=a.currentImage t.place scr;let hd:=a.preflightHead
  let img:Snapshot a.z.2.key a.w.Label a.w.Column t.place scr a.n:=
    core.1.withHostCells t.forms t.sockets t.rules
  (⟨t,img,hd.1,core.1.hostKeys (snapshot_keys a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps t.place scr a.hits) t.forms t.sockets t.rules⟩,core.2+hd.2+6)
def payloadFor : Option (Payload a H scr)×ℕ :=
  let obs:=fetchTile H (⟨a.z.2.key,scr⟩:ShelfKey h) a.keyTariff
  match obs.1 with
  | none=>(none,obs.2+3)
  | some t=>let v:=a.withTile H scr t;(some v.1,obs.2+v.2+5)
theorem payloadFor_absent (hp:placementBook H a.z.2.key=none):
    (a.payloadFor H scr).1=none := by
  have P:=(fetchTile_actual H (⟨a.z.2.key,scr⟩:ShelfKey h) a.keyTariff).1
  change _=(placementBook H a.z.2.key).map _ at P
  rw [hp,Option.map_none] at P;simp only [payloadFor,P]
theorem payloadFor_present (p:Placement H a.z.2.key) (hp:placementBook H a.z.2.key=some p):
    ∃v,(a.payloadFor H scr).1=some v ∧ v.tile=freezeTile H ⟨a.z.2.key,scr⟩ p ∧
      v.head=a.preflightHead.1 ∧ HEq v.img (a.currentImage p scr).1 := by
  let t:=freezeTile H (⟨a.z.2.key,scr⟩:ShelfKey h) p
  let r:=a.withTile H scr t
  refine ⟨r.1,?_,rfl,rfl,?_⟩
  · simp only [payloadFor,fetchTile_at H (⟨a.z.2.key,scr⟩:ShelfKey h) p hp];rfl
  · rfl
#print axioms payloadFor_present
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
