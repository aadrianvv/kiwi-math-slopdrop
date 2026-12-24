import KiwiLean.R199.CrossingScales
import KiwiLean.R199.LateSpectrum

/-!
# R199: a uniform late-spectrum deficit beyond the comparison endpoint

At scales y^t, 1.7 ≤ t ≤ 3a, the Hall cutoff exceeds y^0.63.
There is not enough reciprocal mass above y^0.63 and below y to
account for a crossing. Thus either a non-negligible mass occurs
below the cube root, or the late spectrum incurs a strict deficit.
-/

namespace KiwiLean.R199.Crossing

open Finset Filter Real Upper Mertens
noncomputable section

private theorem cutoff_bound {y t : ℝ} (hy : 1 < y)
    (huge : 10000 ≤ log y) (ht : 1.7 ≤ t) (hn : 1 < ⌊scale y t⌋₊) :
    scale y 0.63 ≤ cutoff ⌊scale y t⌋₊ := by
  let N := ⌊scale y t⌋₊
  have np : (1:ℝ) < N := by exact_mod_cast hn
  have pp := zero_lt_one.trans np
  have hi : scale y t ≤ 2*N := by linarith [Nat.lt_floor_add_one (scale y t)]
  have he := log_le_log (scale_pos _ _) hi
  rw [scale,log_exp,log_mul (by norm_num) pp.ne',scale_mul hn] at he
  have ub : B ≤ 1.65 := (sqrt_le_left (by norm_num)).mpr (by linarith [exp_one_lt_d9])
  have cl := log_pos (cutoff_gt hn)
  apply (le_log_iff_exp_le (zero_lt_one.trans (cutoff_gt hn))).mp
  linarith [mul_le_mul_of_nonneg_right ub cl.le,
    mul_le_mul_of_nonneg_left ht (log_pos hy).le,log_two_lt_d9]

private theorem band_mass {y : ℝ} (hy : 1 < y) (huge : 10000 ≤ log y) :
    mass (primes (scale y 0.63) y) ≤ 0.48 := by
  have ly := log_pos hy
  have hs : 1 < scale y 0.63 := one_lt_exp_iff.mpr (by positivity)
  have he : scale y 0.63 ≤ y := (scale_inc hy (by norm_num : (0.63:ℝ) ≤ 1)).trans_eq
    (scale_one (zero_lt_one.trans hy))
  have hm := (abs_le.mp (harmonic hs he)).2
  have rr : log y / log (scale y 0.63) = 1/0.63 := by
    rw [scale,log_exp]; field_simp
  have im : 8 / log (scale y 0.63) ≤ 0.01 := by
    apply (div_le_iff₀ (log_pos hs)).mpr
    rw [scale,log_exp]; linarith
  have lt : log (1/0.63) < 0.47 := by
    apply (log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.47) 5)
    norm_num [sum_range_succ,Nat.factorial]
  rw [rr] at hm
  linarith

theorem cube_charge {y t : ℝ} (hy : 1 < y) (ht : t ≤ 3*a) (h : Sign) :
    2 * mass (h.early ⌊scale y t⌋₊) ≤ tau (h.negPrimes ⌊y⌋₊) y := by
  have ha : scale y a ≤ y := (scale_inc hy a_lt_one.le).trans_eq (scale_one (zero_lt_one.trans hy))
  have sub : h.early ⌊scale y t⌋₊ ⊆ initial (h.negPrimes ⌊y⌋₊) (scale y a) := by
    intro p hp
    obtain ⟨mem,le⟩ := mem_filter.mp hp
    obtain ⟨prime,neg⟩ := h.mem_negPrimes.mp mem
    have c : (p:ℝ)^3 ≤ (scale y a)^3 := by
      have pu := (Nat.le_floor_iff (scale_pos y t).le).mp le
      rw [Nat.cast_pow] at pu
      refine pu.trans ((scale_inc hy ht).trans_eq ?_)
      rw [scale,scale,← Real.exp_nat_mul]
      norm_num
      ring_nf
    have b : (p:ℝ) ≤ scale y a := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (scale_pos _ _).le c
    exact mem_filter.mpr ⟨h.mem_negPrimes.mpr ⟨Nat.mem_primesLE.mpr
      ⟨Nat.le_floor (b.trans ha),Nat.prime_of_mem_primesLE prime⟩,neg⟩,b⟩
  exact mul_le_mul_of_nonneg_left (mass_mono sub) (by norm_num)

theorem crossing_penalty {y t : ℝ} (hy : 1 < y)
    (huge : 10000 ≤ log y) (ht : 1.7 ≤ t) (ht' : t ≤ 3*a) (hn : 1 < ⌊scale y t⌋₊)
    (h : Sign) (hit : 0.495 ≤ mass (h.negPrimes ⌊y⌋₊))
    (small : tau (h.negPrimes ⌊y⌋₊) y ≤ 0.001) :
    let N := ⌊scale y t⌋₊
    1/40000 ≤ deficit N ((h.truncated N).negPrimes N) := by
  intro N
  let Q := (h.truncated N).negPrimes N
  let D := primes (scale y 0.63) y
  have yn : ⌊y⌋₊ ≤ N := Nat.floor_mono ((scaled_order hy (by linarith : 1 ≤ t)
    (ht'.trans three_a_two.le)).1)
  have sub : h.negPrimes ⌊y⌋₊ ⊆ (Q \ largePrimes N) ∪ D ∪ h.early N := by
    intro p hp
    obtain ⟨prime,neg⟩ := h.mem_negPrimes.mp hp
    have big := Nat.primesLE_mono yn prime
    by_cases low : p ∈ h.early N
    · exact mem_union_right _ low
    refine mem_union_left _ ?_
    by_cases mid : p ∈ largePrimes N
    · exact mem_union_right _ (mem_primes.mpr ⟨Nat.prime_of_mem_primesLE prime,
        (cutoff_bound hy huge ht hn).trans_lt (mem_filter.mp mid).2,
        (Nat.le_floor_iff (zero_lt_one.trans hy).le).mp (Nat.le_of_mem_primesLE prime)⟩)
    · apply mem_union_left
      refine mem_sdiff.mpr ⟨?_,mid⟩
      rw [show Q = _ from h.truncated_primes N]
      exact mem_sdiff.mpr ⟨h.mem_negPrimes.mpr ⟨big,neg⟩,low⟩
  have ma := (mass_mono sub).trans (PhaseRatios.mass_union_le _ _)
  have mb := PhaseRatios.mass_union_le (Q \ largePrimes N) D
  have extra : 0.01 ≤ mass (Q \ largePrimes N) := by
    have bnd : mass D ≤ 0.48 := band_mass hy huge
    have early : 2*mass (h.early N) ≤ 0.001 := (cube_charge hy ht' h).trans small
    linarith only [ma,mb,early,bnd,hit]
  unfold deficit
  change _ ≤ (mass (Q \ largePrimes N))^2/4 +
      (mass (Q \ largePrimes N) - mass (low N (largePrimes N \ Q)))^2 +
      mass (high N (largePrimes N \ Q))/10
  nlinarith [sq_nonneg (mass (Q \ largePrimes N) - mass (low N (largePrimes N \ Q))),
    mass_nonneg (high N (largePrimes N \ Q))]

end
end KiwiLean.R199.Crossing
