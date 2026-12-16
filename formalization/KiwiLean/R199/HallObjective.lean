import KiwiLean.R199.LateMass

/-!
# Upper endpoint for the Hall pair objective

Use the opposite side of the same harmonic and kernel comparisons
that give the lower bound for the Hall example.
-/

namespace KiwiLean.R199.Upper

open Finset Filter Real Mertens Hall
noncomputable section

private theorem pair_lower {N : ℕ} (hn : 1 < N) (big : 8 ≤ log (base N)) :
    2*H B - 32/log (cutoff N) ≤ pair N (largePrimes N) (largePrimes N) := by
  let y := cutoff N
  let A := primes y (N/y)
  have hy : 1 < y := cutoff_gt hn
  have yp := zero_lt_one.trans hy
  have lp := log_pos hy
  have np : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans hn
  have le : y ≤ N/y := (le_div_iff₀ yp).mpr (square_cutoff hn)
  have eq : log (N/y) / log y = B := by
    rw [log_div np.ne' yp.ne', sub_div, scale_eq hn, div_self lp.ne']
    ring
  have sub : A ⊆ largePrimes N := by
    intro p hp
    obtain ⟨prime,lo,hi⟩ := mem_primes.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by
      exact_mod_cast hi.trans (div_le_self np.le hy.le),prime⟩,lo⟩
  have bound : mass A ≤ 3 := (mass_mono sub).trans ((hall_late hn).mass_bound hn big)
  have estimate (p : ℕ) (hp : p ∈ A) :
      kernel y B p * (p:ℝ)⁻¹ - 8/log y * (p:ℝ)⁻¹ ≤
      (p:ℝ)⁻¹ * mass (row N (largePrimes N) p) := by
    obtain ⟨prime,lo,hi⟩ := mem_primes.mp hp
    have pp := yp.trans lo
    have le' : y ≤ (N:ℝ)/p := (le_div_iff₀ pp).mpr (by
      rw [mul_comm]; exact (le_div_iff₀ yp).mp hi)
    have h := (abs_le.mp (harmonic hy le')).1
    rw [log_div np.ne' pp.ne', sub_div, scale_eq hn] at h
    rw [row_hall prime]
    unfold kernel
    linarith [mul_le_mul_of_nonneg_right h (inv_nonneg.mpr pp.le)]
  have sum := sum_le_sum estimate
  rw [sum_sub_distrib, ← mul_sum] at sum
  have err := mul_le_mul_of_nonneg_left bound (show 0 ≤ 8/log y by positivity)
  have ker := (abs_le.mp (kernel_test hy le eq)).1
  rw [log_B] at ker
  apply le_trans _ (pair_mono sub N _)
  change 2*H B - 32/log y ≤ pair N A (largePrimes N)
  have gain : (∑ p ∈ A, kernel y B p * (p:ℝ)⁻¹) - 8/log y * mass A ≤
      pair N A (largePrimes N) := sum
  change -(16/log y * (1/2)) ≤ (∑ p ∈ A, kernel y B p * (p:ℝ)⁻¹) - 2*H B at ker
  simp only [div_eq_mul_inv] at ker err gain ⊢
  linarith

theorem hall_objective {N : ℕ} (hn : 1 < N) (big : 8 ≤ log (base N)) :
    objective N (largePrimes N) ≤ alpha + 40/log (cutoff N) := by
  have hy := cutoff_gt hn
  have le : cutoff N ≤ N := by
    have cp := zero_lt_one.trans hy
    exact (le_mul_of_one_le_right cp.le hy.le).trans (square_cutoff hn)
  have est := (abs_le.mp (harmonic hy le)).2
  have equiv : primes (cutoff N) N = largePrimes N := by simp [largePrimes, primes]
  rw [equiv, scale_eq hn] at est
  have eq : alpha = log (1+B) - 2*H B := by unfold alpha hallD B H; ring
  have pairBound := pair_lower hn big
  unfold objective
  rw [eq]
  simp only [div_eq_mul_inv] at est pairBound ⊢
  linarith

end
end KiwiLean.R199.Upper
