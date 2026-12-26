import KiwiLean.R033.PhysicalInteriorTest
import KiwiLean.R033.NegativeDegree

/-! Compact endpoint tests and the intermediate band give the
literal negative polynomial of full degree. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem terminal_outer {F : FBM (1/2)} {n : ℕ} {K : ℝ} {z : Fin 3 → DyadicWorld F}
    (pass : z ∈ physicalTerminalTest F n K) (rev : Bool) {x : ℝ}
    (lo : exp (-(K / terminalScale n)) ≤ |x|) (hi : |x| ≤ 1) :
    (kac (n+1) (orderedDegree F n rev z)).eval x < 0 := by
  have pos : 0 < terminalScale n := by unfold terminalScale; positivity
  have xp := (exp_pos _).trans_le lo
  let w := -(log |x|) * terminalScale n
  have hw : w ∈ Icc 0 K := by
    refine ⟨mul_nonneg (neg_nonneg.mpr (log_nonpos xp.le hi)) pos.le,?_⟩
    exact (le_div_iff₀ pos).mp (neg_le.mp ((le_log_iff_exp_le xp).mpr lo))
  have eq : exp (-(w / terminalScale n)) = |x| := by
    rw [show w / terminalScale n = -log |x| from mul_div_cancel_right₀ _ pos.ne',
      neg_neg,exp_log xp]
  have H (sg : Bool) : (kac (n+1) (orderedDegree F n rev z)).eval
      ((if sg then -1 else 1) * |x|) < 0 := by
    have h := pass rev sg w hw
    unfold compactKacValue at h
    rw [eq] at h
    cases rev <;> exact h
  by_cases hx : 0 ≤ x
  · simpa [abs_of_nonneg hx] using H false
  · simpa [abs_of_neg (not_le.mp hx)] using H true

theorem ordered_chart (F : FBM (1/2)) (n : ℕ) (z : Fin 3 → DyadicWorld F) (rev : Bool) :
    oldChart n (physicalTerminalWord F n z) rev = orderedDegree F n rev z := by
  cases rev <;> rfl

theorem physical_negative_all {F : FBM (1/2)} {n : ℕ} (even : Even n) (J : ℝ) :
    physicalTerminalTest F n (exp J) ∩ physicalSmallTest F n (exp (-1/(2*exp J))) ∩
      physicalInteriorTest F n J ⊆ physicalTerminalWord F n ⁻¹' negativeDegree n := by
  rintro z ⟨⟨t,s⟩,i⟩
  refine negative_both_charts_global even (physicalTerminalWord F n z) ?_
  intro rev x hx
  rw [ordered_chart]
  rcases le_total |x| (exp (-1/(2*exp J))) with a|a
  · exact s rev x a
  rcases le_total |x| (exp (-(exp J / terminalScale n))) with b|b
  · exact i rev x a b
  exact terminal_outer t rev b hx

#print axioms physical_negative_all
end KiwiLean.R033
