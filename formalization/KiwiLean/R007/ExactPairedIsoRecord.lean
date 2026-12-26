import KiwiLean.R007.ExactIsoShapeIndependent
import KiwiLean.R007.ExactIsoShapeCanonical
import KiwiLean.R007.ExactTruePairAreaMarks
/-! Place the vector weak limits on a **single** four-wing Gaussian
probability space, with two exact original-size pins and no independence
assertion between the two comparisons. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
variable {Ω:Type}[MeasurableSpace Ω]{μ:Measure Ω}[IsProbabilityMeasure μ]

namespace RankedIncoming
variable {a:ℝ}
theorem two_gaussian_pinned_records (p:0<a)(ab:a<SideCLT.b)(x y:RankedIncoming a)
    (J:FourWing a SideCLT.b→ₗᵢ[ℝ]Lp ℝ 2 μ)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) μ)
    {i j:ℕ}(z:Bool→ℝ)(hx:z false= -(x.seq p ab).ξ)(hy:z true= -(y.seq p ab).ξ)
    (F:Fin i→WingProfile)(H:Fin j→WingProfile):
    μ.map (fun v=>(isoShapeRecord p ab.le J false z F v,isoShapeRecord p ab.le J true z H v))=
      ((x.seq p ab).gaussianRecord (cmVec fun i=>(F i).1) (cmVec fun i=>(F i).2)).prod
       ((y.seq p ab).gaussianRecord (cmVec fun k=>(H k).1) (cmVec fun k=>(H k).2)):=by
  rw [(two_iso_shapes_indep p ab.le J law z F H).map_prod_eq_prod_map_map (isoShape_meas p ab.le J false z F).aemeasurable (isoShape_meas p ab.le J true z H).aemeasurable]
  exact congrArg₂ Measure.prod ((x.seq p ab).concrete_gaussian_record_eq SideCLT.temperature_large J law false z hx F)
    ((y.seq p ab).concrete_gaussian_record_eq SideCLT.temperature_large J law true z hy H)

#print axioms two_gaussian_pinned_records
end RankedIncoming
end KiwiLean.R007.BlockFourier.MacroBridge

