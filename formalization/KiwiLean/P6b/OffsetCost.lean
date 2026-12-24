import KiwiLean.P6b.BalancedParts
import KiwiLean.P6b.SpreadParts

/-! The exact gap between the collision budget and a balanced split
with prescribed small class. This controls the lattice penalty from both
sides without estimates on factorials. -/
namespace KiwiLean.P6b.Spread
open Finset
noncomputable section

variable {t n j : ℕ} {a b x : ℝ}

theorem collision_gap (ht : 0 < t) (hj : j ≤ n)
    (hm : (t:ℝ)*a+b = 1) (hx : (t:ℝ)*a^2+b^2 = x) :
    (collision t n j:ℝ) - x*(n:ℝ)^2 =
      (∑ i, ((even t (n-j) i:ℝ)-(n:ℝ)*a)^2) + ((j:ℝ)-(n:ℝ)*b)^2 -
        2*((n:ℝ)*(a-b))*((j:ℝ)-(n:ℝ)*b) := by
  have he : ∑ i, (even t (n-j) i:ℝ) = (n:ℝ)-j := by
    rw [← Nat.cast_sum, even_sum ht, Nat.cast_sub hj]
  have hs : (∑ i, ((even t (n-j) i:ℝ)-(n:ℝ)*a)^2) =
      (∑ i, (even t (n-j) i:ℝ)^2) - 2*((n:ℝ)*a)*((n:ℝ)-j) +
        (t:ℝ)*((n:ℝ)*a)^2 := by
    calc
      _ = ∑ i, ((even t (n-j) i:ℝ)^2 - 2*((n:ℝ)*a)*(even t (n-j) i:ℝ) +
          ((n:ℝ)*a)^2) := sum_congr rfl fun i _ ↦ by ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, he, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
  rw [collision, Fin.sum_univ_castSucc, hs, ← hx]
  simp only [balanced, Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_add, Nat.cast_sum, Nat.cast_pow]
  linear_combination -2*(n:ℝ)^2*a*hm

theorem cost_lower (ht : 0 < t) (hj : j ≤ n)
    (hm : (t:ℝ)*a+b = 1) (hx : (t:ℝ)*a^2+b^2 = x) :
    (n:ℝ)*(a-b)*((n:ℝ)*b-j) ≤ (cost t n j x:ℝ) := by
  have h := collision_gap ht hj hm hx
  have hf := cost_fits (t := t) (n := n) (j := j) (x := x)
  have hs : 0 ≤ ∑ i, ((even t (n-j) i:ℝ)-(n:ℝ)*a)^2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith only [h, hf, hs, sq_nonneg ((j:ℝ)-(n:ℝ)*b)]

private theorem even_near (ht : 0 < t) (hj : j ≤ n) (hm : (t:ℝ)*a+b = 1)
    (hl : 0 ≤ (j:ℝ)-(n:ℝ)*b) (hu : (j:ℝ)-(n:ℝ)*b ≤ 2) (i : Fin t) :
    ((even t (n-j) i:ℝ)-(n:ℝ)*a)^2 ≤ 9 := by
  let q := (n-j)/t
  let r := (n-j)%t
  have he : t*q+r+j = n := by
    unfold q r
    rw [Nat.div_add_mod, Nat.sub_add_cancel hj]
  have hs := split_identity he hm
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have ht₁ : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr ht
  have hr : (r:ℝ) < t := by exact_mod_cast Nat.mod_lt (n-j) ht
  have hq₁ : -3 ≤ (q:ℝ)-(n:ℝ)*a := by
    apply le_of_mul_le_mul_left _ ht'
    linarith only [hs, ht₁, hr, hu]
  have hq₂ : (q:ℝ)-(n:ℝ)*a ≤ 0 := by
    apply le_of_mul_le_mul_left _ ht'
    linarith only [hs, hl, Nat.cast_nonneg (α := ℝ) r]
  have hi : -3 ≤ (even t (n-j) i:ℝ)-(n:ℝ)*a ∧ (even t (n-j) i:ℝ)-(n:ℝ)*a ≤ 3 := by
    change -3 ≤ ((q + if i.val < r then 1 else 0 : ℕ):ℝ)-(n:ℝ)*a ∧
      ((q + if i.val < r then 1 else 0 : ℕ):ℝ)-(n:ℝ)*a ≤ 3
    split_ifs <;> push_cast <;> constructor <;> linarith only [hq₁, hq₂]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hi.1) (sub_nonneg.mpr hi.2)]

/-- A positive offset outside an explicit O(1/n) window costs nothing. -/
theorem cost_zero (ht : 0 < t) (hj : j ≤ n)
    (hm : (t:ℝ)*a+b = 1) (hx : (t:ℝ)*a^2+b^2 = x)
    (hl : 0 ≤ (j:ℝ)-(n:ℝ)*b) (hu : (j:ℝ)-(n:ℝ)*b ≤ 2)
    (hs : 9*(t:ℝ)+4 ≤ (n:ℝ)*(a-b)*((j:ℝ)-(n:ℝ)*b)) :
    cost t n j x = 0 := by
  have he := collision_gap ht hj hm hx
  have hh : (∑ i, ((even t (n-j) i:ℝ)-(n:ℝ)*a)^2) ≤ 9*(t:ℝ) := by
    calc
      _ ≤ ∑ _i : Fin t, (9:ℝ) := sum_le_sum (fun i _ ↦ even_near ht hj hm hl hu i)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hd := pow_le_pow_left₀ hl hu 2
  apply Nat.eq_zero_of_le_zero
  rw [cost_le_iff, Nat.cast_zero]
  linarith only [he, hh, hd, hs, Nat.cast_nonneg (α := ℝ) t]

#print axioms collision_gap
#print axioms cost_lower
#print axioms cost_zero
end
end KiwiLean.P6b.Spread
