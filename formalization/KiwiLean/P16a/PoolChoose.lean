module

public import KiwiLean.P16a.Growth
public import Mathlib.Data.Nat.Choose.Basic

/-! A pool of polynomial size has enough distinct subsets of fixed arity. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter

theorem Growth.eventually_le_choose {m N : ℕ → ℕ} {a b : ℝ} (hm : Growth m a)
    (hN : Growth N b) {r : ℕ} (hb : 0 < b) (ha : a < b*r) :
    ∀ᶠ n in atTop, m n ≤ (N n).choose r := by
  have hc : 0 < 2 ^ r * r.factorial := Nat.mul_pos (Nat.pow_pos (by decide)) r.factorial_pos
  have h₁ := ((Growth.const hc).mul hm).lt (hN.pow r) (by rwa [zero_add])
  have h₂ := (Growth.const (Nat.succ_pos (2*r))).lt hN hb
  filter_upwards [h₁,h₂] with n h hn
  refine Nat.le_of_mul_le_mul_left (le_trans h.le ?_) hc
  calc
    _ ≤ (2 * (N n + 1 - r))^r := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2^r * (N n).descFactorial r := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]

theorem Growth.eventually_sparse_size {m L N : ℕ → ℕ} {a b c : ℝ}
    (hm : Growth m a) (hL : Growth L b) (hN : Growth N c) {r : ℕ} (hr : 3 ≤ r)
    (h : a+b*((r:ℝ)-2) < c*((r:ℝ)-1)) :
    ∀ᶠ n in atTop, 32 * m n * (L n)^(r-2) ≤ (N n)^(r-1) := by
  have h₁ := (((Growth.const (by decide : 0 < 32)).mul hm).mul (hL.pow (r-2))).lt
    (hN.pow (r-1)) (by
      rw [zero_add, Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_sub (by omega : 1 ≤ r),
        Nat.cast_one, Nat.cast_ofNat]
      exact h)
  exact h₁.mono fun _ hh ↦ hh.le

end KiwiLean.P16a
