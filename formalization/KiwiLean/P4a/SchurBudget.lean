import KiwiLean.P4a.TriangularModes

/-! A strictly positive infinite Schur margin for every positive lag.
The normalization is for the slow coordinate after subtracting its regression. -/
namespace KiwiLean.P4a
open Set MeasureTheory Real
noncomputable section

def residualVar (H a w : ℝ) :=
  (∑' n, modeVar H a w n) - ∑' n, (regression H a w n)^2

def rowEnergy (H a w t : ℝ) (n : ℕ) :=
  (rowCoeff a (rate H n) (amplitude H a w n) t)^2 / (1 - exp (-(rate H n)*t)^2)

variable {a w H t : ℝ}

theorem rowEnergy_nonneg (h₁ : H < 1) (ht : 0 < t) (a w : ℝ) (n : ℕ) :
    0 ≤ rowEnergy H a w t n :=
  div_nonneg (sq_nonneg _) (decay_gap (zero_lt_one.trans (rate_gt_one h₁ n)) ht).le

theorem rowEnergy_bound (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : 0 < w) (ht : 0 < t) :
    Summable (rowEnergy H a w t) ∧
    ∑' n, rowEnergy H a w t n < (1 - exp (-a*t)^2) * residualVar H a w := by
  let major := fun n ↦ (1 - exp (-a*t)^2) * (modeVar H a w n - (regression H a w n)^2)
  have he (n : ℕ) : rowEnergy H a w t n < major n := by
    dsimp only [major]
    rw [residual_mode h₁ ha]
    exact row_strict ha (ha'.trans_lt (rate_gt_one h₁ n))
      (amplitude_pos h₀ h₁ ha ha' hw n) ht
  have hm : HasSum major ((1 - exp (-a*t)^2) * residualVar H a w) :=
    ((modeVar_sum h₀ h₁ ha ha' hw).summable.hasSum.sub
      (regression_ell2 h₀ h₁ ha ha' hw).hasSum).mul_left _
  have hs := Summable.of_nonneg_of_le (rowEnergy_nonneg h₁ ht a w)
    (fun n ↦ (he n).le) hm.summable
  exact ⟨hs,hasSum_lt (i := 0) (fun n ↦ (he n).le) (he 0) hs.hasSum hm⟩

def normalizedRow (H a w t : ℝ) (n : ℕ) :=
  rowCoeff a (rate H n) (amplitude H a w n) t / √(residualVar H a w)

def fastDiag (H t : ℝ) (n : ℕ) := exp (-(rate H n)*t)

def schurCost (H a w t : ℝ) (n : ℕ) :=
  (normalizedRow H a w t n)^2 / (1 - (fastDiag H t n)^2)

theorem schurCost_nonneg (h₁ : H < 1) (ht : 0 < t) (a w : ℝ) (n : ℕ) :
    0 ≤ schurCost H a w t n :=
  div_nonneg (sq_nonneg _) (decay_gap (zero_lt_one.trans (rate_gt_one h₁ n)) ht).le

theorem schur_budget (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : 0 < w) (ht : 0 < t) :
    Summable (schurCost H a w t) ∧
    ∑' n, schurCost H a w t n < 1 - exp (-a*t)^2 := by
  have hv : 0 < residualVar H a w := residual_positive h₀ h₁ ha ha' hw
  obtain ⟨hs,hb⟩ := rowEnergy_bound h₀ h₁ ha ha' hw ht
  have he : schurCost H a w t = fun n ↦ rowEnergy H a w t n / residualVar H a w := by
    funext n
    rw [schurCost,normalizedRow,div_pow,sq_sqrt hv.le,rowEnergy,fastDiag,div_right_comm]
  rw [he]
  have hh := hs.hasSum.div_const (residualVar H a w)
  exact ⟨hh.summable,hh.tsum_eq.trans_lt ((div_lt_iff₀ hv).mpr hb)⟩

#print axioms rowEnergy_bound
#print axioms schur_budget
end
end KiwiLean.P4a
