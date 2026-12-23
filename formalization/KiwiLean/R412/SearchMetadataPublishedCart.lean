import KiwiLean.R412.SearchMetadataClockPort
import KiwiLean.R412.SearchMetadataPageDims
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact BoardMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "K" => a.pageKeys p scr
def publishedCart (M:ℕ):=
  let F:=a.pageDims p scr;(S).cartAt K a.o M F.1 F.2.1 F.2.2
theorem publishedCart_public (M:ℕ): HEq (a.publishedCart p scr M) ((S).cellCart K a.o M):=
  (S).cartAt_public K a.o M (a.pageDims p scr).1 (a.pageDims p scr).2.1 (a.pageDims p scr).2.2
#print axioms publishedCart_public
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
