import KiwiLean.S0003.UnitBudget

/-! Accounting for one enlarged group in the sum of capacities.
The additional member can be at any of the retained sites. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real

variable {α : Type*} {s : Finset α} {r κ u b y base : ℝ} {β : ℕ}

lemma extra_price (j : s) (sizes : s → ℝ) (rp : 0 < r) (kp : 0 < κ) (up : 0 < u)
    (floor : ∀ i : s, κ * r^β * (base/u) ≤ sizes i)
    (gain : κ * r^β * (base/u + b*y/u) ≤ sizes j) :
    s.card * base + b*y ≤ (∑ i, sizes i) * u / (κ*r^β) := by
  classical
  let price (i : s) := sizes i * u / (κ*r^β)
  have p : 0 < κ*r^β := by positivity
  have B (i : s) : base + (if i = j then b*y else 0) ≤ price i := by
    unfold price
    rw [le_div_iff₀ p]
    split_ifs with h
    · subst i
      apply le_trans _ (mul_le_mul_of_nonneg_right gain up.le)
      field_simp
      linarith
    apply le_trans _ (mul_le_mul_of_nonneg_right (floor i) up.le)
    rw [add_zero]
    exact le_of_eq (by field_simp)
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ => B i
  rw [Finset.sum_add_distrib] at H
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,price,←Finset.sum_div,←Finset.sum_mul] at H
  exact H

end KiwiLean.S0003.Green
