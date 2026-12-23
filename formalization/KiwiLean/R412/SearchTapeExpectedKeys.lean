import KiwiLean.R412.SearchTapeExpectedCoordinateKeys
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p scr a.o List.mem_finRange)
local notation "P" => (a.expectedPage H scr p)
local notation "M" => (4096*(C).j)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p scr M
local notation "dev" => a.publishedReport p scr
theorem originPointKey (x y:X):((cart).eq x y).1=true↔x=y:=((P).img.pointWire_spec (P).keys x y).1
omit [Nonempty a.z.2.key.Cells] in
theorem originEdgeKey (x y:a.z.2.key.Cells):((dev).edge x y).1=true↔x=y:=((books).es.sameKey_spec (P).img.width x y).1
#print axioms originPointKey
#print axioms originEdgeKey
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
