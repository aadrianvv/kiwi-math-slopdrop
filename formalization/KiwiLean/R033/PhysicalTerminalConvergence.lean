import KiwiLean.R033.PhysicalTerminalFour
import KiwiLean.R033.WindowHistoryConvergence

/-! Conditional weak convergence of the four physical paths along
every sequence of cutoffs tending to infinity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem physical_terminal_convergence (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h : ℕ → ℕ} (big : Tendsto h atTop atTop) (h2 : ∀ n, 2 ≤ h n)
    (s : ℝ) {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :
    ∃ (P : ℕ → ProbabilityMeasure ReverseHistory) (μ : ProbabilityMeasure ReverseHistory),
      Tendsto P atTop (𝓝 μ) ∧ ReverseInvariant μ (reverseProposals F s) s (reverseEndWall s L η) ∧
      (∀ᵐ z ∂(μ : Measure ReverseHistory), Tendsto z atTop (𝓝 0)) ∧
      (∀ n, MeasurePreserving (terminalFour F (h n) s)
        (ProbabilityTheory.cond (Measure.pi (fun _ : Fin 3 => W)) (symmetricFourEvent F (h n) L η))
        (terminalFourLaw (P n) : Measure TerminalFour)) ∧
      Tendsto (fun n => terminalFourLaw (P n)) atTop (𝓝 (terminalFourLaw μ)) := by
  obtain ⟨P,p⟩ := physical_terminal_windows F big h2 s lp η
  obtain ⟨μ,weak,inv,small⟩ := p.convergence (reverseEndWall_cont s L η)
    (fun t _ => reverseEndWall_nonneg lp t) (terminalWall_eventually s L η big)
  exact ⟨P,μ,weak,inv,small,fun n => physical_terminal_four F W ind noise (h2 n) s L η
    (p.law n),terminalFourLaw_tendsto weak⟩

#print axioms physical_terminal_convergence
end KiwiLean.R033
