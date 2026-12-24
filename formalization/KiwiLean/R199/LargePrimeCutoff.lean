import KiwiLean.R199.PrimeCoordinates
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Discarding the largest primes without a Mertens estimate

Use the cofactor as the outer summation variable. Chebyshev at N/m
and the harmonic upper bound give an arbitrarily small loss for
a fixed cutoff N^(1-δ), with δ chosen before N tends to infinity.
-/

namespace KiwiLean.R199.LargePrimeCutoff

open Finset Filter Real
noncomputable section

private def block (N m : ℕ) := (Nat.primesLE ⌊(N:ℝ)/m⌋₊).image fun p => p*m

private theorem cover {A : Finset ℕ} {N : ℕ} (sub : A ⊆ segment N) {y : ℝ} (pos : 0 < y) :
    A \ smooth A ⌊y⌋₊ ⊆ (segment ⌊(N:ℝ)/y⌋₊).biUnion (block N) := by
  intro n hn
  obtain ⟨inside, bad⟩ := mem_sdiff.mp hn
  obtain ⟨low, high⟩ := mem_Icc.mp (sub inside)
  have ex : ¬ ∀ p ∈ n.primeFactors, p ≤ ⌊y⌋₊ :=
    fun h => bad (mem_filter.mpr ⟨inside,h⟩)
  push Not at ex
  obtain ⟨p, hp, large⟩ := ex
  have yp := (Nat.floor_lt pos.le).mp large
  obtain ⟨prime, ⟨m, e⟩, nz⟩ := Nat.mem_primeFactors.mp hp
  have mp : 0 < m := Nat.pos_of_ne_zero (fun eq => nz (by rw [e, eq, mul_zero]))
  have mr : 0 < (m:ℝ) := by exact_mod_cast mp
  have bound : (p:ℝ)*m ≤ N := by exact_mod_cast (e.symm.trans_le high)
  have small : (m:ℝ) ≤ N/y := (le_div_iff₀ pos).mpr (by nlinarith)
  refine mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨mp, Nat.le_floor small⟩, ?_⟩
  exact mem_image.mpr ⟨p, Nat.mem_primesLE.mpr ⟨Nat.le_floor ((le_div_iff₀ mr).mpr bound), prime⟩,
    e.symm⟩

private theorem block_bound {N m : ℕ} {y : ℝ} (hy : 1 < y)
    (cheb : ∀ x : ℝ, y ≤ x → (⌊x⌋₊.primeCounting:ℝ) ≤ (log 4 + 1) * x / log x)
    (hm : m ∈ segment ⌊(N:ℝ)/y⌋₊) :
    ((block N m).card:ℝ) ≤ (4*N/log y) * (m:ℝ)⁻¹ := by
  obtain ⟨lo, hi⟩ := mem_Icc.mp hm
  have pos : 0 < y := zero_lt_one.trans hy
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from lo)
  have upper : (m:ℝ) ≤ N/y := (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
  have large : y ≤ (N:ℝ)/m := (le_div_iff₀ mp).mpr (by
    rw [mul_comm]; exact (le_div_iff₀ pos).mp upper)
  have small : log 4 + 1 ≤ 4 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have ly := log_pos hy
  have lx := log_le_log pos large
  have card : (block N m).card ≤ ⌊(N:ℝ)/m⌋₊.primeCounting :=
    card_image_le.trans_eq (Nat.primesLE_card_eq_primeCounting _)
  refine (Nat.cast_le.mpr card).trans ((cheb _ large).trans ?_)
  calc
    _ ≤ 4 * ((N:ℝ)/m) / log y := by
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right small (by positivity)) ly lx
    _ = _ := by ring

theorem loss_bound {A : Finset ℕ} {N : ℕ} (sub : A ⊆ segment N) {y : ℝ}
    (hy : 1 < y) (hn : y ≤ N)
    (cheb : ∀ x : ℝ, y ≤ x → (⌊x⌋₊.primeCounting:ℝ) ≤ (log 4 + 1) * x / log x) :
    ((A \ smooth A ⌊y⌋₊).card:ℝ) ≤ (4*N/log y) * (1+log ((N:ℝ)/y)) := by
  have pos : 0 < y := zero_lt_one.trans hy
  have ly := log_pos hy
  have ratio : 1 ≤ (N:ℝ)/y := (one_le_div pos).mpr hn
  have cnt := (card_le_card (cover sub pos)).trans card_biUnion_le
  calc
    _ ≤ ∑ m ∈ segment ⌊(N:ℝ)/y⌋₊, ((block N m).card:ℝ) := by exact_mod_cast cnt
    _ ≤ ∑ m ∈ segment ⌊(N:ℝ)/y⌋₊, (4*N/log y) * (m:ℝ)⁻¹ :=
      sum_le_sum fun _ hm => block_bound hy cheb hm
    _ = (4*N/log y) * (harmonic ⌊(N:ℝ)/y⌋₊ : ℝ) := by
      simp only [← mul_sum, segment, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log _ ratio) (by positivity)

theorem eventually_loss {δ : ℝ} (pos : 0 < δ) (small : δ ≤ 1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ A ⊆ segment N,
      ((A \ smooth A ⌊(N:ℝ)^(1-δ)⌋₊).card:ℝ) ≤ 16*δ*N := by
  obtain ⟨T, ht⟩ := eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num))
  have r : 0 < 1-δ := by linarith
  have grow := (tendsto_rpow_atTop r).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have logs := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [grow.eventually (eventually_ge_atTop T),
    grow.eventually (eventually_gt_atTop 1),
    logs.eventually (eventually_ge_atTop (1/δ)), eventually_gt_atTop 1] with N heavy two long big
  intro A sub
  have xn : 1 < (N:ℝ) := by exact_mod_cast big
  have xp := zero_lt_one.trans xn
  have lx := log_pos xn
  change 1/δ ≤ log (N:ℝ) at long
  have yb : (N:ℝ)^(1-δ) ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le xn.le
      (show 1-δ ≤ 1 by linarith)
  change 1 < (N:ℝ)^(1-δ) at two
  change T ≤ (N:ℝ)^(1-δ) at heavy
  refine (loss_bound sub two yb (fun x hx => ht x (le_trans heavy hx))).trans ?_
  rw [log_div xp.ne' (by positivity), log_rpow xp]
  have ln : 1 ≤ δ * log (N:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ pos).mp long
  have comp : 1+ (log (N:ℝ) - (1-δ)*log N) ≤ 2*δ*log N := by linarith
  have dp := mul_pos r lx
  rw [div_mul_eq_mul_div, div_le_iff₀ dp]
  calc
    _ ≤ 4*N * (2*δ*log N) := mul_le_mul_of_nonneg_left comp (by positivity)
    _ ≤ _ := by
      have u := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-δ by linarith)
        (show 0 ≤ 16*δ*N*log N by positivity)
      linarith

end
end KiwiLean.R199.LargePrimeCutoff
