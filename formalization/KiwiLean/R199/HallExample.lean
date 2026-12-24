import KiwiLean.R199.RealSigns
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# R199 §6: the extremal example as a negative fibre

The cutoff is larger than N^(1/3) for N>1. Applying the product formula
to the prime factors, including multiplicities, rules out three large
factors. The real sign's negative fibre is consequently the set with
exactly one large prime factor, not merely an odd number of them.
-/

namespace KiwiLean.R199

open Finset Real
open scoped Classical
noncomputable section

theorem cutoff_cube {N : ℕ} (hn : 1 ≤ N) : (N:ℝ) ≤ (cutoff N)^3 := by
  have he : √(exp 1) ≤ 2 :=
    (sqrt_le_left (by norm_num)).mpr (by linarith [exp_one_lt_three])
  rw [cutoff,← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  refine Real.self_le_rpow_of_one_le (by exact_mod_cast hn) ?_
  rw [← div_eq_inv_mul]
  apply (one_le_div (by positivity)).mpr
  norm_num
  linarith

theorem prime_product_segment {N n : ℕ} (hn : n ∈ segment N) :
    n = ∏ p ∈ Nat.primesLE N, p ^ n.factorization p := by
  obtain ⟨hl,hh⟩ := mem_Icc.mp hn
  have hsub : n.primeFactors ⊆ Nat.primesLE N := by
    intro p hp
    obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hl hdiv).trans hh,hprime⟩
  apply (Nat.prod_primeFactors_pow_factorization (Nat.one_le_iff_ne_zero.mp hl)).trans
  refine prod_subset hsub fun p _ hp => ?_
  have hz : n.factorization p = 0 := by
    by_contra he
    exact hp (Finsupp.mem_support_iff.mpr he)
  rw [hz,pow_zero]

theorem largeCount_le_two {N n : ℕ} (hn : n ∈ segment N) : largeCount N n ≤ 2 := by
  obtain ⟨hl,hh⟩ := mem_Icc.mp hn
  let c := ⌊cutoff N⌋₊+1
  have hc : cutoff N < (c:ℝ) := by
    rw [show (c:ℝ) = (⌊cutoff N⌋₊:ℝ) + 1 by simp [c]]
    exact Nat.lt_floor_add_one _
  have bound : c ^ largeCount N n ≤ n := by
    rw [largeCount,← prod_pow_eq_pow_sum]
    calc
      _ ≤ ∏ p ∈ largePrimes N, p ^ n.factorization p := by
        apply prod_le_prod
        intro p hp
        have hcp : c ≤ p := Nat.succ_le_of_lt (Nat.floor_lt
          (show 0 ≤ cutoff N by unfold cutoff; positivity) |>.mpr (mem_filter.mp hp).2)
        exact Nat.pow_le_pow_left hcp _
      _ ≤ n := by
        refine Nat.le_of_dvd hl ?_
        conv_rhs => rw [prime_product_segment hn]
        exact prod_dvd_prod_of_subset _ (Nat.primesLE N)
          (fun p => p ^ n.factorization p) (filter_subset _ _)
  by_contra! h
  have hpow : c^3 ≤ N := (Nat.pow_le_pow_right (by unfold c; omega) h).trans (bound.trans hh)
  have he : (N:ℝ) < (c:ℝ)^3 :=
    (cutoff_cube (hl.trans hh)).trans_lt (pow_lt_pow_left₀ hc
      (show 0 ≤ cutoff N by unfold cutoff; positivity) (by decide))
  exact he.not_ge (by exact_mod_cast hpow)

theorem hallSign_negative (N : ℕ) : (hallSign N).negative N = extremizer N := by
  ext n
  by_cases hn : n ∈ segment N
  · rw [Sign.mem_negative,extremizer,mem_filter,and_iff_right hn,and_iff_right hn]
    change (-1 : ℝ) ^ largeCount N n = -1 ↔ _
    have h := largeCount_le_two hn
    have hc : largeCount N n = 0 ∨ largeCount N n = 1 ∨ largeCount N n = 2 := by omega
    rcases hc with h|h|h <;> norm_num [h]
  · simp [Sign.mem_negative,extremizer,hn]

end
end KiwiLean.R199
