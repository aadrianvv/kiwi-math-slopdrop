import KiwiLean.R007.ExactIsoShapeCoordinates
import KiwiLean.R007.ExactSeparateShapePins
/-! Place the vector weak limits on a **single** four-wing Gaussian
probability space, with two exact original-size pins and no independence
assertion between the two comparisons. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
variable {Ω:Type}[MeasurableSpace Ω]{μ:Measure Ω}[IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem two_iso_shapes_indep {a b:ℝ}(p:0<a)(h:a≤b)(J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 μ)
    (law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) μ)
    {i j:ℕ}(z:Bool→ℝ)(F:Fin i→WingProfile)(H:Fin j→WingProfile):
    IndepFun (isoShapeRecord p h J false z F) (isoShapeRecord p h J true z H) μ:=by
  let U:=wing p h id continuous_id
  have E:=distinct_shape_record_indep J law U (fun i=>wingCM p h (F i).1) (fun i=>wingCM p h (F i).2)
    (fun k=>wingCM p h (H k).1) (fun k=>wingCM p h (H k).2)
    (fun i=>physicalShift p h false z (F i)) (fun k=>physicalShift p h true z (H k))
  have H1:Measurable (@WithLp.toLp 2 (Fin i→ℝ)):=(PiLp.continuous_toLp 2 _).measurable
  have H2:Measurable (@WithLp.toLp 2 (Fin j→ℝ)):=(PiLp.continuous_toLp 2 _).measurable
  exact E.comp H1 H2


#print axioms two_iso_shapes_indep
end KiwiLean.R007.BlockFourier.MacroBridge
