import KiwiLean.R033.PhysicalNegativeAll

/-! The global negative test agrees with the joint compact test
except for failures of the interior estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem negative_ordered {F : FBM (1/2)} {n : ℕ} (even : Even n) {z : Fin 3 → DyadicWorld F}
    (pass : physicalTerminalWord F n z ∈ negativeDegree n) (rev : Bool) (x : ℝ) :
    (kac (n+1) (orderedDegree F n rev z)).eval x < 0 := by
  let u := physicalTerminalWord F n z
  rw [←ordered_chart]
  cases rev
  · exact pass.2 x
  by_cases hx : x = 0
  · subst x
    simpa only [oldChart,ite_true,←Polynomial.coeff_zero_eq_eval_zero,kac_coeff,
      Nat.zero_lt_succ,Nat.sub_zero] using pass.1
  have E := reverse_eval n u (inv_ne_zero hx)
  rw [inv_inv] at E
  have hp : 0 < x⁻¹^n := lt_of_le_of_ne (even.pow_nonneg _)
    (Ne.symm (pow_ne_zero _ (inv_ne_zero hx)))
  have strict : (printedReverse n u).eval x * x⁻¹^n < 0 := E.trans_lt (pass.2 x⁻¹)
  have goal : (printedReverse n u).eval x < 0 := by
    by_contra! h
    exact (mul_nonneg h hp.le).not_gt strict
  exact goal

theorem negative_to_compact {F : FBM (1/2)} {n : ℕ} (even : Even n) (r K : ℝ) :
    physicalTerminalWord F n ⁻¹' negativeDegree n ⊆
      physicalTerminalTest F n K ∩ physicalSmallTest F n r := by
  intro z hz
  have h := negative_ordered (z:=z) even hz
  constructor
  · intro rev sg w _
    let t := (if sg then (-1:ℝ) else 1) * exp (-(w / terminalScale n))
    cases rev
    · exact h false t
    exact h true t
  exact fun rev x _ => h rev x

theorem negative_compact_error {F : FBM (1/2)} {n : ℕ} (even : Even n) (J : ℝ) :
    (physicalTerminalWord F n ⁻¹' negativeDegree n) ∆
      (physicalTerminalTest F n (exp J) ∩ physicalSmallTest F n (exp (-1/(2*exp J)))) ⊆
      (physicalInteriorTest F n J)ᶜ := by
  rintro z (h|h) hz
  · exact h.2 (negative_to_compact even _ _ h.1)
  exact h.2 (physical_negative_all even J ⟨h.1,hz⟩)

#print axioms negative_compact_error
end KiwiLean.R033
