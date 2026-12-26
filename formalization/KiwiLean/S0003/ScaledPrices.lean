import KiwiLean.S0003.ClusterUpper

/-! A uniform per-group error controls the entire additive price,
independently of the chosen tuple of labels. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Polar
open Arrangement Real

variable {α : Type*} {d : ℕ} {u ζ ε κ r : ℝ}

theorem scaled_prices (s : Finset α) (D : α → Chart d) (Y : s → Finset (Coord d))
    (q : s → ℝ) (kp : 0 < κ) (rp : 0 < r)
    (bound : ∀ j, q j ≤ 2)
    (close : ∀ j : s, |u*q j - u*clusterCapacity (D j) (Y j) u ζ| ≤ ε) :
    (∑ j, κ * (r^(d-2) * q j)) ≤ (s.card * (2 * κ)) * r^(d-2) ∧
    |(∑ j, κ * (r^(d-2) * q j))*u/(κ*r^(d-2)) - totalCost s D Y u ζ| ≤ s.card * ε := by
  constructor
  · have L := Finset.sum_le_sum (s := Finset.univ) fun (j : s) _ =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bound j)
        (pow_nonneg rp.le (d-2))) kp.le
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at L
    exact L.trans (le_of_eq (by ring))
  have E : (∑ j, κ * (r^(d-2) * q j))*u/(κ*r^(d-2)) = ∑ j, u*q j := by
    rw [Finset.sum_mul,Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [E,totalCost,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun j _ => close j)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]

end KiwiLean.S0003.Polar
