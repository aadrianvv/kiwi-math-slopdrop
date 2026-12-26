import KiwiLean.R033.PhysicalDriftSecondSign
import KiwiLean.R033.ForwardLikelyShave
import KiwiLean.R033.NegativeDegree

/-! For negative mean, retain only the negative-argument tests on
the two ends. All sampled coefficients below are still centered. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM

def secondPhysicalEvent (F : FBM (1/2)) (h : ℕ) (L η : ℝ) :=
  physicalSecondSign F h (escapeWindow h) (forwardBarrier h L η)

def symmetricSecondEvent (F : FBM (1/2)) (h : ℕ) (L η : ℝ) :=
  endsEvent (secondPhysicalEvent F h L η) (secondPhysicalEvent F h L η)

def secondConditional (F : FBM (1/2)) (W : Measure (DyadicWorld F)) (L η : ℝ) (n : ℕ) :=
  ProbabilityTheory.cond (Measure.pi (fun _ : Fin 3 => W))
    (symmetricSecondEvent F (terminalCut n) L η)

def physicalDriftWord (F : FBM (1/2)) (n : ℕ) (μ : ℝ) (z : Fin 3 → DyadicWorld F) (i : ℕ) :=
  physicalTerminalWord F n z i - μ

theorem secondPhysicalEvent_meas (F : FBM.{0} (1/2)) (h : ℕ) (L η : ℝ) :
    MeasurableSet (secondPhysicalEvent F h L η) :=
  physical_second_sign_meas F h _ isCompact_Icc (escapeWindow_nonempty h)
    (by unfold forwardBarrier; fun_prop)

theorem symmetricSecond_meas (F : FBM.{0} (1/2)) (h : ℕ) (L η : ℝ) :
    MeasurableSet (symmetricSecondEvent F h L η) := by
  have ma := secondPhysicalEvent_meas F h L η
  exact (ma.preimage (measurable_pi_apply (0 : Fin 3))).inter
    (ma.preimage (measurable_pi_apply (1 : Fin 3)))

#print axioms secondPhysicalEvent_meas
#print axioms symmetricSecond_meas
end KiwiLean.R033
