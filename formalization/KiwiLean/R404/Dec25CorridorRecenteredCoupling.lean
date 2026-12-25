import KiwiLean.R404.Dec25CorridorFullTranslation
import KiwiLean.R404.TriangularSpatialRounding

/-! Any a.s. coupling of literal critical meshes in the original full
quad topology remains an a.s. coupling when recentered at a rounded
macroscopic point. The shifted fields live on the same samples. Their
individual laws are exactly the critical product law at every scale. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter Topology TopologicalSpace MeasureTheory GPSPlane GPSBoundary
open KiwiLean.R398.Arm (critical)
variable [MetrizableSpace Bound]

omit [MetrizableSpace Bound] in
private theorem scaled_neg_site (R:ℝ)(a:Site):GPSPlane.scaled R (-a) = -GPSPlane.scaled R a := by
  have eq:equilateral (-a)+equilateral a=0:=by
    rw [←equilateral_add,neg_add_cancel]
    exact norm_eq_zero.mp euclideanRadius_zero
  have neg:=eq_neg_of_add_eq_zero_left eq
  simp only [GPSPlane.scaled,neg,smul_neg]

theorem recentered_full_state {Ω:Type*}[MeasurableSpace Ω]{μ:Measure Ω}
    (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (F:ℕ→Ω→Config)(law:∀n,MeasurePreserving (F n) μ (siteLaw critical))(S:Ω→Bound)
    (conv:∀ᵐ w ∂μ,Tendsto (fun n=>boundaryFullEncode (R n) (rp n) (F n w)) atTop (𝓝 (S w))):
    ∀z:ℝ×ℝ,
      (∀n,MeasurePreserving (fun w=>shiftConfig (latticeFloorSite (R n) z) (F n w)) μ (siteLaw critical)) ∧
      ∀ᵐ w ∂μ,Tendsto (fun n=>boundaryFullEncode (R n) (rp n) (shiftConfig (latticeFloorSite (R n) z) (F n w))) atTop
        (𝓝 (translateBound (-(equilateralCoordinates z)) (S w))) := by
  intro z
  constructor
  · intro n
    exact (measurePreserving_shiftConfig critical (latticeFloorSite (R n) z)).comp (law n)
  filter_upwards [conv] with w original
  let a:=fun n=>latticeFloorSite (R n) z
  have loc:Tendsto (fun n=>GPSPlane.scaled (R n) (-(a n))) atTop (𝓝 (-(equilateralCoordinates z))):=by
    simp_rw [scaled_neg_site]
    change Tendsto (fun n=> -scaledEquilateral (R n) (latticeFloorSite (R n) z)) atTop (𝓝 (-equilateralCoordinates z))
    exact ((tendsto_scaledEquilateral_floor z).comp inf).neg
  apply (cofinal_translateBound _ _ loc _ _ original).congr
  intro n
  simpa only [neg_neg] using translate_boundaryFullEncode (R n) (rp n) (-(a n)) (F n w)

#print axioms recentered_full_state
end KiwiLean.R404.Triangular.DiskThreshold
end

