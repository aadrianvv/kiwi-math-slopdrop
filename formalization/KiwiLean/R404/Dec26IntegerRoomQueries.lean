import KiwiLean.R404.Dec26IntegerRoomScaling
import KiwiLean.R404.Dec25CorridorMeasurableCross

/-! The sharp common-scale queries have no probabilistic or limit hypotheses. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set
structure Query where
  domain : Rect
  left : Rect
  right : Rect
  colour : Bool
  proper : domain.xlo < domain.xhi ∧ domain.ylo < domain.yhi
  left_inside : left.inside domain
  right_inside : right.inside domain
  left_active : left.xlo ≤ left.xhi ∧ left.ylo ≤ left.yhi
  right_active : right.xlo ≤ right.xhi ∧ right.ylo ≤ right.yhi
  apart : Disjoint left.sites right.sites

def Query.hit (q:Query)(n:ℕ):Set Config:=
  colourCross (room q.domain n).sites (room q.left n).sites (room q.right n).sites q.colour


end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
