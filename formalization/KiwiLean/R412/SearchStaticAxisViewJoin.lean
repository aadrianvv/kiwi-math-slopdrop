import KiwiLean.R412.SearchStaticAxisViewSites
import KiwiLean.R412.SearchStaticValidTransport
set_option autoImplicit false
set_option maxHeartbeats 45000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter Adaptive Spread
variable {h n:ℕ}
attribute [local irreducible] computedView incumbentView computedCheck
theorem checkedView (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) : computedCheck rows o z tb base a=true ↔ (incumbentView rows o z tb base a).2.Valid :=
  (computedCheck_valid rows o z tb base a).trans (valid_copy (computedView rows o z tb base a).2 (incumbentView rows o z tb base a).2 (view_count rows o z tb base a) (view_left rows o z tb base a) (view_right rows o z tb base a) (view_norm rows o z tb base a) (view_radial rows o z tb base a) (view_site rows o z tb base a) (view_pair rows o z tb base a))
#print axioms checkedView
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
