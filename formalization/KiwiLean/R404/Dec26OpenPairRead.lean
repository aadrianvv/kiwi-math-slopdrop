import KiwiLean.R404.Dec26IntegerOpenPorts

noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set
def Query.openAt (Q:Query)(p q:ℝ)(n:ℕ):Set Config:=
  colourCross (room Q.domain n).sites (openPort Q.left n p) (openPort Q.right n q) Q.colour
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
