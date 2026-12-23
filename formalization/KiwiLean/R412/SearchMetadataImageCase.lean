import KiwiLean.R412.SearchStaticSourceBudgets
import KiwiLean.R412.SearchMetadataSnapshot
/-! Raw physical snapshot of a genuine accepted source. No comparison
with a solution or previously measured aggregate is part of this type. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
abbrev currentImage:=snapshot a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
