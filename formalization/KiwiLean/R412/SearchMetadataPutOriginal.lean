import KiwiLean.R412.SearchMetadataPageWriter
import KiwiLean.R412.SearchMetadataOriginalPage
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
theorem put_original_page (host:(∃p,placementBook H a.z.2.key=some p) ∧ Nonempty a.z.2.key.Cells)
    (w:ℕ) (eq:w=a.d) (hp:placementBook H a.z.2.key=some p):
    (a.put H scr host w eq).1=a.originalPage p scr:=
  (a.put_page_eq H scr host w eq p hp).trans (a.expected_original p scr)
#print axioms put_original_page
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end