import KiwiLean.R412.ShortArithmetic
import KiwiLean.R412.ClockParameters
import Mathlib.Data.Nat.Log

/-!
# R412: the exact number and size of the scales

Choose the least power of the manuscript radix above n². Keep all
scale entries rational and prove the real radix recurrence used
by the clock. The width parameter accounts for the complete
chart allowance, as in §5.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Adaptive.ScaleTable
open Bump.Parameters

def depth (n b : ℕ) := (b+1)^2 * Nat.clog 2 (2*n)
def width (n b : ℕ) := 4096 * depth n b
def base (n b : ℕ) := (100000000 * width n b)^12
def last (n b : ℕ) := Nat.clog (base n b) (n^2)
def entry (n b i : ℕ) : ℚ := (base n b:ℚ)^(last n b-i)

variable {n : ℕ} (b : ℕ) (hn : 0 < n)

include hn

theorem depth_pos : 1 ≤ depth n b := by
  have hc : 0 < Nat.clog 2 (2*n) := Nat.clog_pos (by decide) (by omega)
  unfold depth
  exact Nat.mul_pos (by positivity) hc

theorem size : b ≤ width n b := by
  have hc : 0 < Nat.clog 2 (2*n) := Nat.clog_pos (by decide) (by omega)
  have := Nat.le_mul_of_pos_right ((b+1)^2) hc
  unfold width depth
  nlinarith

theorem base_pos : 1 < base n b := by
  have h := depth_pos b hn
  unfold base width
  exact lt_of_lt_of_le (show 1 < (2:ℕ)^12 by decide) (Nat.pow_le_pow_left (by omega) _)

omit hn in
theorem cardinal : 2*n ≤ 2^depth n b :=
  (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ (by positivity)))

theorem count : last n b + 1 ≤ width n b := by
  have h : last n b ≤ depth n b * 2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((show n ≤ 2*n by omega).trans
      ((cardinal (n := n) b).trans (Nat.pow_le_pow_left (base_pos b hn) _))) _
  have := depth_pos b hn
  unfold width
  omega

theorem large : (n:ℝ)^2 ≤ (entry n b 0:ℝ) := by
  have hh : n^2 ≤ base n b ^ last n b := Nat.le_pow_clog (base_pos b hn) _
  simpa only [entry,Nat.sub_zero,Rat.cast_pow,Rat.cast_natCast] using
    (show (n:ℝ)^2 ≤ (base n b:ℝ)^last n b by exact_mod_cast hh)

theorem one_le (i : ℕ) : 1 ≤ (entry n b i:ℝ) := by
  simp only [entry,Rat.cast_pow,Rat.cast_natCast]
  exact one_le_pow₀ (by exact_mod_cast (base_pos b hn).le)

theorem decreasing : Antitone (fun i => (entry n b i:ℝ)) := by
  intro i j hij
  simp only [entry,Rat.cast_pow,Rat.cast_natCast]
  exact pow_le_pow_right₀ (by exact_mod_cast (base_pos b hn).le) (by omega)

omit hn in
theorem stop : (entry n b (last n b):ℝ) = 1 := by simp [entry]

omit hn in
theorem recurrence (j : ℕ) (hj : j < last n b) :
    (entry n b j:ℝ) = radix (width n b) * (entry n b (j+1):ℝ) := by
  rw [entry,entry,show last n b-j = last n b-(j+1)+1 by omega,pow_succ']
  simp [base,radix]

theorem top : base n b ^ last n b ≤ base n b * n^2 := by
  by_cases hh : last n b = 0
  · rw [hh,pow_zero]
    exact Nat.mul_pos (by have := base_pos b hn; omega) (by positivity)
  have ht := Nat.pow_lt_of_lt_clog (b := base n b) (x := n^2)
    (y := last n b-1) (show last n b-1 < last n b by omega)
  calc
    _ = base n b * base n b^(last n b-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    _ ≤ _ := Nat.mul_le_mul_left _ ht.le

theorem bits {r : ℕ} (h : base n b * n^2 ≤ 2^r) (i : ℕ) : Short r (entry n b i) := by
  have ht := (Nat.pow_le_pow_right (show 0 < base n b from by have := base_pos b hn; omega)
    (Nat.sub_le (last n b) i)).trans ((top b hn).trans h)
  simpa only [entry,Nat.cast_pow] using Short.nat ht

end KiwiLean.R412.Adaptive.ScaleTable
