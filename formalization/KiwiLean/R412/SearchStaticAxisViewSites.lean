import KiwiLean.R412.SearchStaticAxisViewProjection
set_option autoImplicit false
set_option maxHeartbeats 45000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter Adaptive Spread
variable {h n:ℕ}
attribute [local irreducible] computedView incumbentView siteNumber
theorem view_site (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) (j:Fin ((computedView rows o z tb base a).1+1)) : (computedView rows o z tb base a).2.sites j=(incumbentView rows o z tb base a).2.sites (j.cast (congrArg (·+1) (view_count rows o z tb base a))) := sites_on_indices (computedView rows o z tb base a).2.sites (incumbentView rows o z tb base a).2.sites (siteNumber rows o z tb base a) (view_count rows o z tb base a) (index_read rows o z tb base a) (index_target rows o z tb base a) j
#print axioms view_site
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
