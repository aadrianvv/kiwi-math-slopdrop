import KiwiLean.R033.DoubleShell

/-! Absorb the two cap prices by taking the height moment at a sufficiently large exponent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem double_shell_geometric (F : FBM.{0} (1/2)) (G : PathLaw stationary) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {l : ℝ} {K : ℕ}, l ≤ reverseClock 0 1 → reverseClock 0 K ≤ l →
      ∀ n : ℕ, cappedMass F G l K ((n+1 : ℕ) : ℝ) ≤ cappedMass F G l K n +
        B * exp (-1) ^ n * (exteriorPrice F l K 0)^2 := by
  obtain ⟨C,cp,pay⟩ := exterior_ratio_upper
  let a := 2 * C * (2 * exp 1)
  have ap : 0 ≤ a := by unfold a; positivity
  obtain ⟨B,bp,shell⟩ := double_shell F G (by positivity : 0 < a+1)
  refine ⟨B * exp a,by positivity,?_⟩
  intro l K wide cover n
  let d := joinWidth (n+1)
  have dp : 0 ≤ d := joinWidth_nonneg (by positivity)
  have bd := pay F wide cover dp (exteriorCap d) (exteriorCap_cont d) (fun _ _ => le_rfl)
  rw [Nat.cast_add,Nat.cast_one]
  refine (shell wide cover _ (Nat.cast_nonneg n)).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ exteriorPrice F l K
    (exteriorCap d) from measureReal_nonneg) bd 2) (by positivity)).trans_eq ?_
  rw [mul_pow,← exp_nat_mul,←exp_nat_mul]
  have e : exp (-((a+1)*n)) * exp ((2:ℕ) * (C*d)) = exp a * exp ((n:ℝ) * -1) := by
    rw [← exp_add,← exp_add]
    unfold a d joinWidth
    push_cast
    congr 1
    ring
  rw [←mul_assoc, mul_assoc B, e]
  ring

#print axioms double_shell_geometric
end KiwiLean.R033
