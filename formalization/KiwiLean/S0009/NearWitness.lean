import Mathlib.MeasureTheory.Measure.Real
import KiwiLean.S0009.WalkCut
import KiwiLean.S0009.NearDrift

/-! Nearby witness events require a large independent increment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

def GaussianCost (μ : Measure Path) : Prop :=
  ∀ m n : ℕ, m < n → ∀ u : ℝ, 0 ≤ u →
    μ.real {w | u ≤ (position (shift w m) (n-m) : ℝ)} ≤
      exp (-(u^2/(2*((n:ℝ)-m))))

lemma near_witness {μ : Measure Path} [IsProbabilityMeasure μ] (ind : iIndepFun coordinate μ)
    (tail : GaussianCost μ) {m n : ℕ} (p : m < n) {x y : ℝ} (xp : 10 ≤ x) (q : x ≤ y) :
    μ.real (Witness m x ∩ Witness n y) ≤
      exp 2 * μ.real (Witness m x) * exp (-(1/32*penalty m n y)) := by
  rcases le_or_gt 40 (penalty m n y) with l|l
  · let u := y * ((n:ℝ)-m) / (4*√n)
    let B : Set Path := {w | u ≤ (position w (n-m) : ℝ)}
    have d : MeasurableSet B := measurableSet_le measurable_const
      ((measurable_of_countable (fun z : ℤ => (z:ℝ))).comp (position_meas _))
    have L : Witness m x ∩ Witness n y ⊆ Witness m x ∩ {w | shift w m ∈ B} := by
      rintro w ⟨a,b⟩
      refine ⟨a,?_⟩
      have E := congrArg (fun z : ℤ => (z:ℝ)) (position_add w m (n-m))
      simp only [Int.cast_add,Nat.add_sub_of_le p.le] at E
      change u ≤ (position (shift w m) (n-m):ℝ)
      exact (near_drift p xp q l).trans (by linarith [a.2.2.1,b.2.1])
    have yp : 0 < y := by linarith
    have mp : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast p)
    have H := tail m n p u (by unfold u;positivity)
    unfold u at H
    rw [near_exponent p] at H
    apply (measureReal_mono L).trans
    rw [witness_indep ind _ _ d]
    exact mul_le_mul (le_mul_of_one_le_left measureReal_nonneg (one_le_exp (by norm_num)))
      H measureReal_nonneg (by positivity)
  apply (measureReal_mono inter_subset_left).trans
  rw [mul_comm (exp 2),mul_assoc,←exp_add]
  exact le_mul_of_one_le_right measureReal_nonneg (one_le_exp (by linarith))

end KiwiLean.S0009
