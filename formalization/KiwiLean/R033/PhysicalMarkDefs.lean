import KiwiLean.R033.SignBlockPriceDefs
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

def physicalMark (F:FBM (1/2))(n:ℕ)(z:SignBlock F n):ℝ:=sqrt (signBlockPrice F n z/(2*(n:ℝ)))

theorem physicalMark_meas (F:FBM (1/2))(n:ℕ):Measurable (physicalMark F n):=
  continuous_sqrt.measurable.comp ((signBlockPrice_meas F n).div_const _)

theorem physicalMark_sq (F:FBM (1/2))(n:ℕ)(z:SignBlock F n):
    physicalMark F n z^2=signBlockPrice F n z/(2*(n:ℝ)):=Real.sq_sqrt (div_nonneg (by unfold signBlockPrice pathLoss finiteGap brownPrice cellEnvelopeSq;positivity) (by positivity))

#print axioms physicalMark_sq
end KiwiLean.R033
