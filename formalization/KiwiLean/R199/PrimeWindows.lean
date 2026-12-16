import KiwiLean.R199.DivisorVariance
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reciprocal mass in translated prime windows

The ratio 2.02 is chosen strictly above the ratio of the two elementary
Chebyshev constants. We only require a fixed positive multiple of
1/j in windows (a⋅3^j, 2.02a⋅3^j], uniformly for 1 ≤ a ≤ 3^j.
-/

namespace KiwiLean.R199.PrimeWindows

open Finset Filter Real
noncomputable section

def window (x : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊101/50*x⌋₊) \ Nat.primesLE ⌊x⌋₊

theorem mem {x : ℝ} (pos : 0 < x) {p : ℕ} (h : p ∈ window x) :
    p.Prime ∧ x < p ∧ (p:ℝ) ≤ 101/50*x := by
  obtain ⟨inside, outside⟩ := mem_sdiff.mp h
  obtain ⟨hi, prime⟩ := Nat.mem_primesLE.mp inside
  have above : ⌊x⌋₊ < p := lt_of_not_ge (fun le => outside (Nat.mem_primesLE.mpr ⟨le,prime⟩))
  exact ⟨prime, (Nat.floor_lt pos.le).mp above,
    (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))⟩

private theorem theta_lower :
    ∀ᶠ x : ℝ in atTop, 692/1000*x ≤ Chebyshev.theta x := by
  have slow := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound
    (show (0:ℝ) < 1/10000 by norm_num)
  filter_upwards [slow, eventually_ge_atTop 10000] with x h big
  have pos : 0 < x := by linarith
  have one : 1 ≤ x := by linarith
  have ln := log_nonneg one
  rw [Real.norm_of_nonneg ln, Real.norm_of_nonneg (Real.rpow_nonneg pos.le _),
    ← sqrt_eq_rpow] at h
  have sq := Real.sq_sqrt pos.le
  have l : log (x+2) ≤ 2*log x := by
    have le : x+2 ≤ x^2 := by nlinarith
    simpa only [Real.log_pow, Nat.cast_ofNat] using log_le_log (by positivity) le
  have rt : Real.sqrt x ≤ x := by nlinarith [Real.sqrt_nonneg x]
  refine le_trans ?_ (Chebyshev.theta_ge' one)
  linarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg x),
    mul_le_mul_of_nonneg_left (le_of_lt log_two_gt_d9) (sub_nonneg.mpr one)]

private theorem theta_window :
    ∀ᶠ x : ℝ in atTop, x/200 ≤ ∑ p ∈ window x, log p := by
  obtain ⟨T, ht⟩ := eventually_atTop.mp theta_lower
  filter_upwards [eventually_ge_atTop T, eventually_gt_atTop 1] with x big one
  have pos : 0 < x := zero_lt_one.trans one
  have l : x ≤ 101/50*x := by linarith
  have hi := ht _ (big.trans l)
  have bd : log 4 ≤ 139/100 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9]
  have lo := (Chebyshev.theta_le_log4_mul_x pos.le).trans (mul_le_mul_of_nonneg_right bd pos.le)
  rw [Chebyshev.theta_eq_sum_primesLE] at hi lo
  have eq := sum_sdiff (f := fun p : ℕ => log p) (Nat.primesLE_mono (Nat.floor_mono l))
  unfold window
  linarith

private theorem window_upper {i : ℕ} (large : 1 ≤ i) {a : ℝ} (pos : 1 ≤ a)
    (bound : a ≤ 3^i) :
    ∑ p ∈ window (a*3^i), log p ≤ 18 * (a*3^i) * i * mass (window (a*3^i)) := by
  have ap : 0 < a := zero_lt_one.trans_le pos
  have ip : (1:ℝ) ≤ i := by exact_mod_cast large
  let x := a * 3^i
  have xp : 0 < x := by unfold x; positivity
  have log3 : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have scale : log (3*x) ≤ 6*i := by
    unfold x
    rw [log_mul (by norm_num) (by positivity), log_mul ap.ne' (by positivity), log_pow]
    have ha := log_le_log ap bound
    rw [log_pow] at ha
    nlinarith
  rw [mass, mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨_, lo, hi⟩ := mem xp hp
  have pp := xp.trans lo
  have upper : (p:ℝ) ≤ 3*x := by linarith
  change log p ≤ 18 * x * i * (p:ℝ)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ pp]
  have lg := (log_le_log pp upper).trans scale
  exact (mul_le_mul lg upper pp.le (by positivity)).trans_eq (by ring)

theorem eventually_mass :
    ∀ᶠ i : ℕ in atTop, ∀ a : ℝ, 1 ≤ a → a ≤ 3^i →
      (i:ℝ)⁻¹ ≤ 3600 * mass (window (a*3^i)) := by
  obtain ⟨T, ht⟩ := eventually_atTop.mp theta_window
  have grow := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 3 by norm_num)
  filter_upwards [grow.eventually (eventually_ge_atTop T), eventually_ge_atTop 1] with i big pos
  intro a lo hi
  have ip : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i from pos)
  have xp : 0 < a*3^i := mul_pos (zero_lt_one.trans_le lo) (by positivity)
  have t : T ≤ a*3^i := big.trans (le_mul_of_one_le_left (by positivity) lo)
  have both := (ht _ t).trans (window_upper pos lo hi)
  rw [inv_le_iff_one_le_mul₀ ip]
  apply le_of_mul_le_mul_left _ xp
  linarith

end
end KiwiLean.R199.PrimeWindows
