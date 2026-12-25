import KiwiLean.R398.MirrorGrowth
import KiwiLean.R398.RSWOneInputComplete
import KiwiLean.R398.Dec25StripCriterion
/-! Unchanged original public endpoint; implementation split into resource-bounded imports. -/
namespace KiwiLean.R398.Arm
theorem critical_stripRSW : ∃ p : ℝ, StripRSW p := RingRSW.assemble_stripRSW
#print axioms critical_stripRSW
end KiwiLean.R398.Arm
