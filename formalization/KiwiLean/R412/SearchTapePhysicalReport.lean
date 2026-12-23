import KiwiLean.R412.SearchTapeReportPorts
import KiwiLean.R412.SearchTapeReportDevice
import KiwiLean.R412.SearchMetadataFaceCharges
import KiwiLean.R412.SearchMetadataPublishedCart

/-! Specialize the report device to one actually emitted immutable page.
Only stored rows, static shape/host data, and the original source index
are read by the construction; a prepared row is not a runtime argument. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork Bump.Exact Adaptive
namespace PriceCase
open Markers Stretch.Cone.Run Stretch Spread
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "K" => a.pageKeys p scr
variable [Nonempty a.z.2.key.Cells]
local notation "C" => a.w.toCode p scr a.o List.mem_finRange
theorem publishedReport_fields : (a.publishedReport p scr).Models (C).scales (C).chart:=by
  let book:=((S).ordinals K).1.es
  have G:=snapshot_board a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
  have X:=snapshot_columns a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
  have Q:=snapshot_scalars a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
    a.G a.graph a.conn a.two a.trees
  have F:=a.all_scalars_fit p scr 0
  have rail (e:a.z.2.key.Cells) (x:a.z.2.key.Points (X:=Fin a.n)):=
    snapshot_rail a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits e x (Fin.last _)
  exact ⟨fun y _=>a.publishedFace_reads p scr y,G.1,X.1,(K).points.2,book.total,
    fun x z=>((S).pointWire_spec K x z).1,fun e f=>(book.sameKey_spec (S).width e f).1,
    ⟨F.2.2.2.1.1,Q.2.2.2.1⟩,⟨F.2.2.2.2.1.1,Q.2.2.2.2.1⟩,
    fun e x=>⟨by change 0<value [false,true];decide,(rail e x).1⟩,fun e=>(rail e (.inl a.o)).2.2.2.1⟩
#print axioms publishedReport_fields
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
