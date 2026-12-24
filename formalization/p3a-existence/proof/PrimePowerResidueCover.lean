import PrimePowerRadialIntegrality
namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- Each of the a nonzero-offset residue streams is its own weighted cover.
The offset condition prevents the initial zero from being included. -/
theorem prime_power_residue_cover {a p : ℕ} (B : Finset ℕ)
    (D : Multiset ℕ) (G : ℕ → ℕ) (hG0 : G 0 = 0)
    (hG : ∀ j > 0, (∑ k ∈ B, G (j - a*k)) = 1 + D.count (p^j))
    (r : ℕ) (hr0 : 0 < r) (hr : r ≤ a) (t : ℕ) :
    (∑ k ∈ B, if k ≤ t then G (r+a*(t-k)) else 0) = 1 + D.count (p^(r+a*t)) := by
  have H := hG (r+a*t) (by omega)
  convert H using 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k ≤ t
  · rw [ite_eq_left hk, Nat.mul_sub_left_distrib, Nat.add_sub_assoc (Nat.mul_le_mul_left _ hk)]
  · rw [ite_eq_right hk]
    have hlt : t+1 ≤ k := by omega
    have Hle := Nat.mul_le_mul_left a hlt
    rw [Nat.mul_add, mul_one] at Hle
    rw [Nat.sub_eq_zero_of_le (by omega),hG0]

#print axioms prime_power_residue_cover
end KiwiLean.P3a
