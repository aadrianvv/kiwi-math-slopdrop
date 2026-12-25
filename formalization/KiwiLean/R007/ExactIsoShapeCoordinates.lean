import KiwiLean.R007.ExactPinnedRecordProfile
/-! Place the vector weak limits on a **single** four-wing Gaussian
probability space, with two exact original-size pins and no independence
assertion between the two comparisons. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
variable {Ω:Type}[MeasurableSpace Ω]{μ:Measure Ω}[IsProbabilityMeasure μ]

def isoShapeRecord {a b:ℝ}(p:0<a)(h:a≤b)(J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 μ)
    {j:ℕ}(s:Bool)(z:Bool→ℝ)(F:Fin j→WingProfile):Ω→RecordSpace j:=
  affineRecord J (fun i=>physicalResidual p h s (F i)) (fun i=>physicalShift p h s z (F i))

omit [IsProbabilityMeasure μ] in
theorem isoShape_meas {a b:ℝ}(p:0<a)(h:a≤b)(J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 μ)
    {j:ℕ}(s:Bool)(z:Bool→ℝ)(F:Fin j→WingProfile):Measurable (isoShapeRecord p h J s z F):=
  affineRecord_measurable J (fun i=>physicalResidual p h s (F i)) (fun i=>physicalShift p h s z (F i))


#print axioms isoShape_meas
end KiwiLean.R007.BlockFourier.MacroBridge
