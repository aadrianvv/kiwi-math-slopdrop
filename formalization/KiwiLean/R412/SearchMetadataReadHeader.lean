import KiwiLean.R412.SearchMetadataHeaders
import KiwiLean.R412.SearchMetadataImageCase
import KiwiLean.R412.SearchMetadataWireCount
/-! Bind the header machine to the *actual* point and complete label list
in the once-per-record preflight. The supported-label sublist may be very
different, and is not used in the encoded width. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter
variable {X I:Type}
def readHeaders (h i D:ℕ) (xs:List X) (all:List I): Headers×ℕ :=
  let m:=wireLength xs;let l:=wireLength all;let v:=headers h i m.1 D l.1
  (v.1,m.2+l.2+v.2+4)
namespace PriceCase
variable {h k:ℕ} (a:PriceCase h k)
abbrev preflightHead:=readHeaders h a.z.2.key.level.val a.z.1.val a.cache.points.1 a.cache.labels.1
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
