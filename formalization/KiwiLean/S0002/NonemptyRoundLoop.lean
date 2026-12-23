import KiwiLean.S0002.NegativeTrialFrame
import KiwiLean.S0002.RadialPullback

namespace KiwiLean.S0002.PhysicalFourier.NegativeTrial
noncomputable section
open Real Set MeasureTheory
open _root_.KiwiLean.S0002.Pullback
open scoped NNReal Interval

def referenceLoop : RoundSpeedLoop E := by
  have ba : Function.Antiperiodic b π := by intro t; simp [b,orbitPoint,Real.cos_add_pi,Real.sin_add_pi,neg_smul,add_comm]
  have bs : ContDiff ℝ 1 b := by unfold b orbitPoint; fun_prop
  refine ⟨b,bs.contDiffOn.absolutelyContinuousOnInterval,ba,b_unit,1,by norm_num,?_⟩
  exact Filter.Eventually.of_forall fun t => by change ‖deriv (orbitPoint e g) t‖=1;rw [(deriv_point e g t).deriv];exact v_unit t

instance : Nonempty (RoundSpeedLoop E) := ⟨referenceLoop⟩

end
end KiwiLean.S0002.PhysicalFourier.NegativeTrial
