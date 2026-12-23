import KiwiLean.R412.SearchStaticAxisViews
set_option autoImplicit false
set_option maxHeartbeats 45000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter Adaptive Spread
variable {h n:ℕ}
theorem view_count (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) : (computedView rows o z tb base a).1=(incumbentView rows o z tb base a).1 := rowAxis_count rows o z tb base a
#print axioms view_count
theorem view_left (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) : (computedView rows o z tb base a).2.left=(incumbentView rows o z tb base a).2.left := (rowAxis_ends rows o z tb base a).1
#print axioms view_left
theorem view_right (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) : (computedView rows o z tb base a).2.right=(incumbentView rows o z tb base a).2.right := (rowAxis_ends rows o z tb base a).2.1
#print axioms view_right
theorem view_norm (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) : (computedView rows o z tb base a).2.norm=(incumbentView rows o z tb base a).2.norm := (rowAxis_ends rows o z tb base a).2.2
#print axioms view_norm
theorem view_radial (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) (x:z.2.key.Points (X:=Fin n)) : (computedView rows o z tb base a).2.radial x=(incumbentView rows o z tb base a).2.radial x := rowAxis_radial rows o z tb base a x
#print axioms view_radial
theorem view_pair (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (tb:TagTable z.2.key n) (base:z.2.key.Palette) (a:z.2.key.Cells) (x y:z.2.key.Points (X:=Fin n)) : (computedView rows o z tb base a).2.pair x y=(incumbentView rows o z tb base a).2.pair x y := rowAxis_pair rows o z tb base a x y
#print axioms view_pair
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
