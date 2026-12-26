import KiwiLean.R033.InitialPairMixing
import KiwiLean.R033.PhysicalTerminalReplacement

/-! Discard the unused third sample and retain both marked worlds
with their exact product law under the symmetric barrier. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def firstWorlds (F : FBM.{0} (1/2)) (w : Fin 3 → DyadicWorld F) := (w 0,w 1)

theorem conditional_worlds (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h : ℕ} (h2 : 2 ≤ h) {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :
    ∃ V : ProbabilityMeasure (DyadicWorld F),
      (V : Measure _) = ProbabilityTheory.cond W (terminalEvent F h 0 (terminalWall 0 L η h)) ∧
      MeasurePreserving (firstWorlds F)
        (ProbabilityTheory.cond (Measure.pi (fun _ : Fin 3 => W)) (symmetricFourEvent F h L η))
        ((V : Measure _).prod (V : Measure _)) := by
  let f := terminalWall 0 L η h
  let A := terminalTest (terminalStart h 0) 0 f
  let Q := clipBrownWindow F (exp_pos _) (exp_le_exp.mpr (reverseWindow_lt (terminalStart_wide h2 0)).le)
  have pair := physical_terminal_law F W ind noise h 0 Q
  have ma : MeasurableSet A := terminalTest_meas ..
  have nz : Q.rowMeasure A ≠ 0 := by
    have pos : 0 < Q.rowMeasure.real A := terminalTest_mass (terminalStart_wide h2 0) Q
      (fun t _ => mul_nonneg lp (exp_pos _).le)
    intro e
    rw [measureReal_def,e,ENNReal.toReal_zero] at pos
    exact pos.false
  have hpos : W (terminalEvent F h 0 f) ≠ 0 := by
    rw [terminalEvent_pair,pair.measure_preimage (ma.prod ma).nullMeasurableSet,Measure.prod_prod]
    exact mul_ne_zero nz nz
  let V : ProbabilityMeasure (DyadicWorld F) :=
    ⟨ProbabilityTheory.cond W (terminalEvent F h 0 f),cond_isProbabilityMeasure hpos⟩
  refine ⟨V,rfl,?_⟩
  have me : MeasurableSet (symmetricPhysicalEvent F h L η) := by
    rw [← terminalWall_event F h 0 L η,terminalEvent_pair]
    exact pair.measurable (ma.prod ma)
  have pres := conditioned_preserving (first_two_of_three W) (me.prod me)
  rw [conditioned_square] at pres
  simp only [symmetricFourEvent,physical_wall_ends,V,f,terminalWall_event]
  exact pres

#print axioms conditional_worlds
end KiwiLean.R033
