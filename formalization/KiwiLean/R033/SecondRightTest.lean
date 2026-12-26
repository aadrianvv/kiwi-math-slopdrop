import KiwiLean.R033.SecondDriftClock
import KiwiLean.R033.DriftCylinder

/-! On the negative-argument terminal interval the alternating drift contributes at most twice the mean before normalization. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

def secondRightTest (F : FBM (1/2)) (n : ℕ) (μ K : ℝ) :=
  {z | ∀ rev : Bool, ∀ w ∈ Icc 0 K,
    (kac (n+1) (driftOrdered F n μ rev z)).eval (-exp (-(w / terminalScale n))) < 0}

theorem secondRight_zero (F : FBM (1/2)) (n : ℕ) (K : ℝ) :
    secondRightTest F n 0 K =
      {z | ∀ rev : Bool, ∀ w ∈ Icc 0 K,
        (kac (n+1) (orderedDegree F n rev z)).eval (-exp (-(w / terminalScale n))) < 0} := by
  have e : driftOrdered F n 0 = orderedDegree F n := by
    funext rev z i
    exact sub_zero _
  rw [secondRightTest,e]

theorem secondRight_shift (F : FBM (1/2)) (n : ℕ) (μ : ℝ) (rev : Bool)
    (z : Fin 3 → DyadicWorld F) {w : ℝ} (wp : 0 ≤ w) :
    let x := exp (-(w / terminalScale n))
    |(kac (n+1) (driftOrdered F n μ rev z)).eval (-x) -
      compactKacValue n (physicalTerminalWord F n z) rev true w| ≤ |μ| * 2 := by
  intro x
  have xp : 0 ≤ x := (exp_pos _).le
  have one : x ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr
    (div_nonneg wp (by unfold terminalScale; positivity)))
  let s := ∑ j ∈ Finset.range (n+1), (-x)^j
  have low : 0 ≤ s := by
    have le : (-x)^(n+1) ≤ 1 := (le_abs_self _).trans (by
      rw [abs_pow,abs_neg,abs_of_nonneg xp]; exact pow_le_one₀ xp one)
    apply nonneg_of_mul_nonneg_left _ (by linarith : 0 < 1 - -x)
    unfold s
    rw [geom_sum_mul_neg]
    exact sub_nonneg.mpr le
  have high : s ≤ 2 := by
    simpa only [s,ite_true,neg_one_mul,secondDriftScale,mul_one] using
      second_drift_polynomial xp one n true
  have eq : compactKacValue n (physicalTerminalWord F n z) rev true w =
      (kac (n+1) (orderedDegree F n rev z)).eval (-x) := by
    cases rev <;> simp only [compactKacValue,ite_true,neg_one_mul,ite_false,Bool.false_eq_true] <;> rfl
  rw [eq]
  have sub : (kac (n+1) (driftOrdered F n μ rev z)).eval (-x) -
      (kac (n+1) (orderedDegree F n rev z)).eval (-x) = -μ*s := by
    rw [kac_eval,kac_eval,←Finset.sum_sub_distrib]
    unfold s
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold driftOrdered
    ring
  rw [sub,abs_mul,abs_neg,abs_of_nonneg low]
  exact mul_le_mul_of_nonneg_left high (abs_nonneg _)

#print axioms secondRight_shift
end KiwiLean.R033
