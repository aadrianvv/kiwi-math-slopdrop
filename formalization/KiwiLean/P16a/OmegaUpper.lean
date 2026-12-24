module

public import KiwiLean.P16a.OmegaUpperHarmonic

/-! Upper tail for the number of distinct prime factors. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Finset Real

private lemma omega_weight_bound {z : ℝ} (hz : 1 < z) (n : ℕ) :
    (#{x ∈ Icc 1 n | z * log (log n) ≤ (x.primeFactors.card:ℝ)} : ℝ) *
      exp (z * log (log n) * log z) ≤
      n * exp ((z-1) * ∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹) := by
  refine le_trans ?_ (prime_factor_moment n (Nat.primesLE n) (sub_nonneg.mpr hz.le))
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun x : ℕ => z * log (log n) ≤ (x.primeFactors.card:ℝ)) (Icc 1 n))
    (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro x hx
  obtain ⟨hm,hz'⟩ := mem_filter.mp hx
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz' (log_pos hz).le)
  rw [exp_nat_mul, exp_log (zero_lt_one.trans hz)] at he
  rw [inter_eq_left.mpr (primeFactors_subset Subset.rfl hm),add_sub_cancel]
  exact he

/-- An exponential moment at z gives the large-deviation rate
z log z - z + 1 for the upper tail of the distinct prime-factor count. -/
theorem omega_upper {z b : ℝ} (hz : 1 < z) (hb : b < z*log z-z+1) :
    ∀ᶠ n : ℕ in atTop, (#{x ∈ Icc 1 n | z * log (log n) ≤ (x.primeFactors.card:ℝ)} : ℝ) ≤
      (n:ℝ)/(log n)^b := by
  obtain ⟨C,hC⟩ := OmegaUpper.prime_inverse_upper
  have hlim := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have he := hlim.eventually_ge_atTop ((z-1)*C/(z*log z-z+1-b))
  filter_upwards [eventually_ge_atTop 2,he] with n hn hJ
  change (z-1)*C/(z*log z-z+1-b) ≤ log (log n) at hJ
  have hl := log_pos (by exact_mod_cast hn : 1 < (n:ℝ))
  have hs : (z-1) * (∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹) ≤
      z * log (log n) * log z - log (log n)*b := by
    linarith only [(div_le_iff₀ (sub_pos.mpr hb)).mp hJ,
      mul_le_mul_of_nonneg_left (hC n hn) (sub_nonneg.mpr hz.le)]
  apply (mul_le_mul_iff_left₀ (exp_pos (z * log (log n) * log z))).mp
  refine (omega_weight_bound hz n).trans
    ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr hs) (Nat.cast_nonneg n)).trans_eq ?_)
  rw [exp_sub,rpow_def_of_pos hl]
  ring

end KiwiLean.P16a
