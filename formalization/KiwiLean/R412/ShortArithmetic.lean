import KiwiLean.R412.RowBits
import Mathlib.Data.Rat.Lemmas

/-!
# R412: arithmetic on the size bounds of rational data

Coarse linear bit bounds suffice, since each right side is built
using a bounded number of arithmetic operations. No common input
denominator is required.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Adaptive.Short

variable {b c : ℕ} {p q : ℚ}

theorem mono (h : Short b q) (hl : b ≤ c) : Short c q :=
  ⟨h.1.trans (pow_le_pow_right₀ (by norm_num) hl),
   h.2.trans (pow_le_pow_right₀ (by norm_num) hl)⟩

theorem nat {n : ℕ} (h : n ≤ 2^b) : Short b n := by
  rw [Short,Rat.den_natCast,Rat.num_natCast,abs_of_nonneg (Int.natCast_nonneg _)]
  exact ⟨one_le_pow₀ (by norm_num),by exact_mod_cast h⟩

theorem zero : Short b 0 := by simpa using nat (b := b) (Nat.zero_le _)
theorem one : Short b 1 := by simpa using nat (b := b) (one_le_pow₀ (by norm_num))

theorem neg (hp : Short b p) : Short b (-p) := by simpa [Short] using hp

theorem inv (hp : Short b p) : Short b (p⁻¹) := by
  constructor
  · rw [Rat.den_inv]
    split
    · exact one_le_pow₀ (by norm_num)
    · have h : (p.num.natAbs : ℤ) ≤ 2^b := by simpa using hp.2
      exact_mod_cast h
  · rw [Rat.num_inv,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    have hs : |p.num.sign| ≤ 1 := by
      rcases Int.sign_trichotomy p.num with h|h|h <;> simp [h]
    exact (mul_le_of_le_one_left (Int.natCast_nonneg _) hs).trans (by exact_mod_cast hp.1)

theorem combine (hd : p.den ≤ 2^b) (hq : |p| ≤ (2:ℚ)^c) : Short (b+c) p := by
  refine ⟨hd.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..)),?_⟩
  have hh : |(p.num:ℚ)| ≤ (2:ℚ)^(b+c) := by
    rw [← Rat.mul_den_eq_num,abs_mul,pow_add,mul_comm]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (by exact_mod_cast hd) hq (abs_nonneg _) (by positivity)
  exact_mod_cast hh

theorem times (hp : Short b p) (hq : Short c q) : Short (b+c+(b+c)) (p*q) := by
  apply combine
  · rw [pow_add]
    exact (Nat.le_of_dvd (Nat.mul_pos p.den_pos q.den_pos) (Rat.mul_den_dvd ..)).trans
      (Nat.mul_le_mul hp.1 hq.1)
  · rw [pow_add,abs_mul]
    exact mul_le_mul hp.bound hq.bound (abs_nonneg _) (by positivity)

theorem divide (hp : Short b p) (hq : Short c q) : Short (b+c+(b+c)) (p/q) := by
  rw [div_eq_mul_inv]
  exact hp.times hq.inv

theorem minus (hp : Short b p) (hq : Short c q) : Short (b+c+(b+c+1)) (p-q) := by
  apply combine
  · rw [pow_add]
    exact (Nat.le_of_dvd (Nat.mul_pos p.den_pos q.den_pos) (Rat.sub_den_dvd ..)).trans
      (Nat.mul_le_mul hp.1 hq.1)
  · rw [pow_succ,mul_two]
    exact (abs_sub ..).trans (add_le_add
      (hp.bound.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..)))
      (hq.bound.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left ..))))

end KiwiLean.R412.Adaptive.Short
