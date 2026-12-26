import KiwiLean.R033.SecondInteriorBound
import KiwiLean.R033.SecondDiskApprox
import KiwiLean.R033.SecondRightTest

/-! A translated polynomial is controlled by one compact terminal sign and the ordinary small disk, together with the interior event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem drift_ordered_chart (F : FBM (1/2)) (n : ℕ) (μ : ℝ)
    (z : Fin 3 → DyadicWorld F) (rev : Bool) :
    oldChart n (physicalDriftWord F n μ z) rev = driftOrdered F n μ rev z := by
  cases rev <;> rfl

theorem second_outer {F : FBM (1/2)} {n : ℕ} {K μ : ℝ} {z : Fin 3 → DyadicWorld F}
    (pass : z ∈ secondRightTest F n μ K) (rev : Bool) {x : ℝ}
    (xn : x < 0) (lo : exp (-(K / terminalScale n)) ≤ |x|) (hi : |x| ≤ 1) :
    (kac (n+1) (driftOrdered F n μ rev z)).eval x < 0 := by
  have pos : 0 < terminalScale n := by unfold terminalScale; positivity
  have xp := (exp_pos _).trans_le lo
  let w := -(log |x|) * terminalScale n
  have hw : w ∈ Icc 0 K := by
    refine ⟨mul_nonneg (neg_nonneg.mpr (log_nonpos xp.le hi)) pos.le,?_⟩
    exact (le_div_iff₀ pos).mp (neg_le.mp ((le_log_iff_exp_le xp).mpr lo))
  have eq : exp (-(w / terminalScale n)) = |x| := by
    rw [show w / terminalScale n = -log |x| from mul_div_cancel_right₀ _ pos.ne',
      neg_neg,exp_log xp]
  have t := pass rev w hw
  rw [eq,abs_of_neg xn,neg_neg] at t
  exact t

theorem negative_drift_ordered {F : FBM (1/2)} {n : ℕ} {μ : ℝ} (even : Even n) {z : Fin 3 → DyadicWorld F}
    (pass : physicalDriftWord F n μ z ∈ negativeDegree n) (rev : Bool) (x : ℝ) :
    (kac (n+1) (driftOrdered F n μ rev z)).eval x < 0 := by
  let u := physicalDriftWord F n μ z
  rw [←drift_ordered_chart]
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

theorem second_to_compact {F : FBM (1/2)} {n : ℕ} (even : Even n) (μ r K : ℝ) :
    physicalDriftWord F n μ ⁻¹' negativeDegree n ⊆
      secondRightTest F n μ K ∩ secondSmallTest F n μ r := by
  intro z hz
  have h := negative_drift_ordered (z:=z) (μ:=μ) even hz
  exact ⟨fun rev w _ => h rev _,fun rev x _ => h rev x⟩

theorem second_negative_all {F : FBM (1/2)} {n : ℕ} (even : Even n) (μ J : ℝ) :
    secondRightTest F n μ (exp J) ∩ secondSmallTest F n μ (exp (-1/(2*exp J))) ∩
      secondInteriorTest F n μ J ⊆ physicalDriftWord F n μ ⁻¹' negativeDegree n := by
  rintro z ⟨⟨t,s⟩,i⟩
  refine negative_both_charts_global even (physicalDriftWord F n μ z) ?_
  intro rev x hx
  rcases le_total |x| (exp (-1/(2*exp J))) with a|a
  · rw [drift_ordered_chart]
    exact s rev x a
  by_cases b : x < 0 → |x| ≤ exp (-(exp J / terminalScale n))
  · exact i rev x a hx b
  push Not at b
  rw [drift_ordered_chart]
  exact second_outer t rev b.1 b.2.le hx

#print axioms second_negative_all
end KiwiLean.R033
