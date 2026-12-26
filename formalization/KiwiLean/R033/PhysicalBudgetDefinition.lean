import KiwiLean.R033.PhysicalMarkDefs
import KiwiLean.R033.PhysicalStreamDefs
import KiwiLean.R033.PrefixCutGeometry
/-! Genuine finite sum of normalized physical block errors at the compact right end. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
def normalizedRightBudget (F:FBM (1/2))(h:ℕ)(v:DyadicWorld F):ℝ:=
  ∑i∈range (prefixCover h),sqrt (actualStart i)/sqrt ((h:ℝ)+2)*physicalMark F (2^i) (v i)

#print axioms normalizedRightBudget
end KiwiLean.R033
