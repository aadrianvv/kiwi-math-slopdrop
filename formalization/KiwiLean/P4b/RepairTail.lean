import KiwiLean.P4b.LagLoss

/-! Uniform absorption of polynomial factors by the slower covariance
tail. The extra factor 1+L is what allows linear strictness near 1/2. -/
namespace KiwiLean.P4b
open Real Set
noncomputable section

variable {l m t κ c D : ℝ}

theorem weight_mono (h : κ ≤ l) (ht : 0 ≤ t) : lagWeight l t ≤ lagWeight κ t :=
  mul_le_mul_of_nonneg_left (mode_bound ht h) (by positivity)

theorem weight_shift (l κ t : ℝ) :
    lagWeight l t = exp (-(l-κ)*t) * lagWeight κ t := by
  unfold lagWeight
  rw [mul_left_comm (exp _), ← exp_add, show -(l-κ)*t + -κ*t = -l*t by ring]

private theorem weighted_twice (hl : 0 < l) (ht : 0 ≤ t) :
    (1+t)*((1+t)*lagWeight l t) ≤ (1+2/l)*(1+2/(l/2))*lagWeight (l/4) t := by
  calc
    _ ≤ (1+t)*((1+2/l)*lagWeight (l/2) t) :=
      mul_le_mul_of_nonneg_left (weighted_absorb hl ht) (by positivity)
    _ = (1+2/l)*((1+t)*lagWeight (l/2) t) := by ring
    _ ≤ (1+2/l)*((1+2/(l/2))*lagWeight (l/2/2) t) :=
      mul_le_mul_of_nonneg_left (weighted_absorb (by positivity) ht) (by positivity)
    _ = _ := by rw [show l/2/2=l/4 by ring, mul_assoc]

theorem repair_tail (hl : 0 < l) (hκ : κ < l/4) (hD : 0 < D) (hc : 0 < c) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t : ℝ, L ≤ t →
      D*(1+L)*(1+t)*lagWeight l t ≤ c*lagWeight κ t := by
  let B := (1+2/l)*(1+2/(l/2))
  let r := l/4-κ
  have hr : 0 < r := sub_pos.mpr hκ
  let L := max 1 (D*B/(c*r))
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨L,hL,?_⟩
  intro t ht
  have ht' : 0 ≤ t := by linarith
  have he : D*B*exp (-r*t) ≤ c := by
    have hh : D*B/(c*r) ≤ t := (le_max_right _ _).trans ht
    rw [div_le_iff₀ (by positivity)] at hh
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith only [hh, mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r*t)) hc.le, hc]
  have hw := weight_nonneg l t
  calc
    _ = D*((1+L)*((1+t)*lagWeight l t)) := by ring
    _ ≤ D*((1+t)*((1+t)*lagWeight l t)) := by gcongr
    _ ≤ D*(B*lagWeight (l/4) t) := mul_le_mul_of_nonneg_left (weighted_twice hl ht') hD.le
    _ = D*B*exp (-r*t)*lagWeight κ t := by rw [weight_shift (l/4) κ, ← mul_assoc, ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right he (weight_nonneg _ _)

#print axioms repair_tail
end
end KiwiLean.P4b
