import KiwiLean.R033.SecondRightTest
import KiwiLean.R033.TwinLift
import KiwiLean.R033.SecondTerminalBudget

/-! Compare a translated terminal decision on the negative axis with the corresponding signed Gaussian tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

def secondError (F : FBM (1/2)) (n : ℕ) (μ K : ℝ) (z : Fin 3 → DyadicWorld F) :=
  wholeRightError F n K z + |μ| * 2 / sqrt (terminalScale n)

theorem second_terminal_bound (F : FBM.{0} (1/2)) (n : ℕ) (μ : ℝ) (z : Fin 3 → DyadicWorld F)
    {K b : ℝ} (bound : ∀ w : ℝ, 0 ≤ w → w ≤ K → ∀ rev sg : Bool,
      |wholeRightTarget F n z rev sg w| ≤ wholeRightError F n K z)
    (small : secondError F n μ K z < b) :
    let a := fun rev w => terminalJoined (terminalRatio n) rev true
      (signedTerminalFour F (terminalCut n) z) w
    ((∀ rev : Bool, ∀ w ∈ Icc 0 K, a rev w ≤ -b) → z ∈ secondRightTest F n μ K) ∧
    (z ∈ secondRightTest F n μ K → ∀ rev : Bool, ∀ w ∈ Icc 0 K, a rev w ≤ b) := by
  intro a
  let c := fun w => exp (-(w / terminalScale n)*2) / sqrt (terminalScale n)
  have cp (w) : 0 < c w := by unfold c terminalScale; positivity
  let v := physicalTerminalWord F n z
  let r := fun rev w => (kac (n+1) (driftOrdered F n μ rev z)).eval (-exp (-(w / terminalScale n)))
  have err (rev : Bool) (w : ℝ) (hw : w ∈ Icc 0 K) : |c w * r rev w - a rev w| < b := by
    let x := compactKacValue n v rev true w
    have eq : wholeRightTarget F n z rev true w = c w * x - a rev w := by
      unfold wholeRightTarget
      dsimp only
      rw [sub_div,terminalJoined_read]
      exact congrArg (· - a rev w) (div_mul_eq_mul_div _ _ _).symm
    have high := bound w hw.1 hw.2 rev true
    rw [eq] at high
    have sh : |r rev w - x| ≤ |μ| * 2 := secondRight_shift F n μ rev z hw.1
    have weak : c w ≤ 1 / sqrt (terminalScale n) :=
      div_le_div_of_nonneg_right (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg hw.1 (by unfold terminalScale; positivity))) (by norm_num)))
        (sqrt_nonneg _)
    refine lt_of_le_of_lt (abs_sub_le _ (c w*x) _) (lt_of_le_of_lt ?_ small)
    rw [←mul_sub,abs_mul,abs_of_pos (cp w)]
    unfold secondError
    rw [add_comm]
    apply add_le_add high
    exact (mul_le_mul weak sh (abs_nonneg _) (by positivity)).trans_eq (by ring)
  constructor
  · intro test rev w hw
    exact neg_of_mul_neg_right (by linarith only [(abs_lt.mp (err rev w hw)).2,test rev w hw] :
      c w * r rev w < 0) (cp w).le
  intro test rev w hw
  have neg := mul_neg_of_pos_of_neg (cp w) (show r rev w < 0 from test rev w hw)
  linarith only [(abs_lt.mp (err rev w hw)).1,neg]

#print axioms second_terminal_bound
end KiwiLean.R033
