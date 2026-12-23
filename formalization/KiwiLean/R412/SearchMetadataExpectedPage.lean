import KiwiLean.R412.SearchMetadataPageMeta
import KiwiLean.R412.SearchMetadataReadHeader
import KiwiLean.R412.SearchMetadataNamedKeys
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] (H:Diagram V E)
    (scr:a.z.2.key.Script)
/-- Whole dependent page equality. Downstream transports by ordinary
rewriting; no independent equalities of arbitrary equivalences are assumed. -/
def expectedPage (p:Placement H a.z.2.key) : PageMeta H a.z scr :=
  ⟨a.w.Label,a.w.Column,freezeTile H ⟨a.z.2.key,scr⟩ p,(a.currentImage p scr).1,a.preflightHead.1,
     snapshot_keys a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits,a.o⟩
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
