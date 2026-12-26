import KiwiLean.R404.Dec26IntegerRoomQueries

/-! Literal positive Cartesian aperture of a sharp integer terminal.
In the physical plane this is the open parallelogram specified by
the inverse axial coordinates, not its Cartesian bounding box. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory KiwiLean.R404.GPSRoom
open scoped Topology Classical

def apertureWidth (m:ℕ):ℝ:=(1/(m:ℝ))/2

def openPort (P:Rect)(n:ℕ)(d:ℝ):Set Site:=
  cartCenter (mesh n) ⁻¹' {z|rectGauge (lo P) (hi P) (cartAxes z)<d}

theorem mem_openPort {P:Rect}{n:ℕ}{d:ℝ}(p:0<d)(z:Site):
    z∈openPort P n d ↔
      axialAt (mesh n) z∈Ioo ((lo P).1-d) ((hi P).1+d) ×ˢ Ioo ((lo P).2-d) ((hi P).2+d):=by
  simp only [openPort,mem_preimage,mem_ofPred_eq,cart_axes_center,rectGauge_lt p,mem_prod,mem_Ioo]
  tauto

def Query.soft (Q:Query)(m n:ℕ):Set Config:=
  colourCross (room Q.domain n).sites (openPort Q.left n (apertureWidth m))
    (openPort Q.right n (apertureWidth m)) Q.colour


#print axioms mem_openPort
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
