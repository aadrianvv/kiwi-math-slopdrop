import KiwiLean.R404.Dec26OrdinaryEnclosingRoom
import KiwiLean.R404.Dec26OrdinaryColourCoding

/-! Source-facing two-orientation wrapper. All colour-blind geometry
is untouched, and the negative colour comes from the same unreplaced
microscopic bits on the original probability space. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical

def EnclosingHexList.of_red_on_literal_sign {Ω:Type*}[MeasurableSpace Ω]{μ:Measure Ω}
    {F:ℕ→Ω→Config}{a b:ℝ×ℝ}{col:Bool}
    (R:EnclosingHexList μ (fun n x=>redRepresentative col (F n x)) a b true):
    EnclosingHexList μ F a b col where
  sites:=R.sites
  finite:=R.finite
  encloses:=R.encloses
  boundary:=R.boundary
  list:=R.list.from_red

theorem literal_red_field_preserving {Ω:Type*}[MeasurableSpace Ω]{μ:Measure Ω}{F:ℕ→Ω→Config}
    (m:∀n,MeasurePreserving (F n) μ (siteLaw critical))(col:Bool)(n:ℕ):
    MeasurePreserving (fun x=>redRepresentative col (F n x)) μ (siteLaw critical):=
  (red_law col).comp (m n)

#print axioms EnclosingHexList.of_red_on_literal_sign
#print axioms literal_red_field_preserving
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
