import KiwiLean.R033.TwinBudget

/-! The four-channel terminal test simultaneously approximates the two single-sign decisions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

def twinRead (F : FBM.{0} (1/2)) (n : ℕ) :=
  signedTerminalFour (secondBrown F) (terminalCut n) ∘ twinLift F

def twinTest (F : FBM (1/2)) (n : ℕ) (μ K : ℝ) :=
  secondRightTest F n μ K ×ˢ secondRightTest F n μ K

theorem twin_decision (F : FBM.{0} (1/2)) (n : ℕ) (μ K : ℝ) (even : Even n)
    (z : TwinEnd F)
    (good : ∀ i : Fin 3, ∀ j, fullPrimitiveMatch F (2^j) (z.1 i j))
    (good' : ∀ i : Fin 3, ∀ j, fullPrimitiveMatch F (2^j) (z.2 i j))
    (b : ℝ) (tiny : twinError F n μ K z < b) :
    (twinRead F n z ∈ compactTerminalTest K (terminalRatio n) (-b) → z ∈ twinTest F n μ K) ∧
    (z ∈ twinTest F n μ K → twinRead F n z ∈ compactTerminalTest K (terminalRatio n) b) := by
  have l := second_terminal_bound F n μ z.1 (fun _ hw hw' rev sg =>
    whole_right_sample_error F even z.1 good hw hw' rev sg) (max_lt_iff.mp tiny).1
  have r := second_terminal_bound F n μ z.2 (fun _ hw hw' rev sg =>
    whole_right_sample_error F even z.2 good' hw hw' rev sg) (max_lt_iff.mp tiny).2
  constructor
  · intro step
    exact ⟨l.1 (fun rev w hw => step rev false w hw),r.1 (fun rev w hw => step rev true w hw)⟩
  intro both rev sg w hw
  cases sg
  · exact l.2 both.1 rev w hw
  exact r.2 both.2 rev w hw

#print axioms twin_decision
end KiwiLean.R033
