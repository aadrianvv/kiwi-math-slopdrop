import KiwiLean.R033.SignedTerminalWall
import Mathlib.MeasureTheory.Measure.DiracProba

/-! Compact terminal probabilities converge with a moving reflection
parameter and an independent moving threshold, including zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem compactTerminalTest_meas (K j b : ℝ) : MeasurableSet (compactTerminalTest K j b) :=
  (compactTerminalEvent_closed K).measurableSet.preimage measurable_prodMk_left

theorem compactTerminalTest_prod (K j b : ℝ) (P : ProbabilityMeasure TerminalFour) :
    ((diracProba (j,b)).prod P : Measure TerminalState) (compactTerminalEvent K) =
      (P : Measure TerminalFour) (compactTerminalTest K j b) := by
  change (Measure.dirac (j,b)).prod (P : Measure TerminalFour) _ = _
  rw [Measure.dirac_prod,Measure.map_apply measurable_prodMk_left
    (compactTerminalEvent_closed K).measurableSet]
  rfl

theorem compactTerminal_limit {μ : ProbabilityMeasure ReverseHistory}
    (null : NoSignedContact (μ.map (reverseSignedAt 0))) {K : ℝ} (kp : 0 ≤ K)
    {P : ℕ → ProbabilityMeasure TerminalFour} (weak : Tendsto P atTop (𝓝 (signedFourLaw μ)))
    {j b : ℕ → ℝ} {a c : ℝ} (jt : Tendsto j atTop (𝓝 a)) (bt : Tendsto b atTop (𝓝 c)) :
    Tendsto (fun n => (P n : Measure TerminalFour).real (compactTerminalTest K (j n) (b n)))
      atTop (𝓝 ((signedFourLaw μ : Measure TerminalFour).real (compactTerminalTest K a c))) := by
  let Q := fun n => (diracProba (j n,b n)).prod (P n)
  let U := (diracProba (a,c)).prod (signedFourLaw μ)
  have tw : Tendsto Q atTop (𝓝 U) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (((continuous_diracProba.tendsto _).comp (jt.prodMk_nhds bt)).prodMk_nhds weak)
  have zero : (U : Measure TerminalState) (frontier (compactTerminalEvent K)) = 0 := by
    change (Measure.dirac (a,c)).prod (signedFourLaw μ : Measure TerminalFour) _ = 0
    rw [Measure.dirac_prod,Measure.map_apply measurable_prodMk_left isClosed_frontier.measurableSet]
    exact null.terminal_frontier kp a c
  have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' tw zero
  simp only [Q,U,compactTerminalTest_prod] at H
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp H

#print axioms compactTerminal_limit
end KiwiLean.R033
