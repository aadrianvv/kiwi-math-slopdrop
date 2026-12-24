import KiwiLean.P16a.LogFactor
import KiwiLean.P16a.TiltedUpper
import KiwiLean.P16a.GlobalSubcritical
import KiwiLean.P16a.GlobalLower
import KiwiLean.P16a.Transition
import KiwiLean.P16a.DenseEquivalent
import KiwiLean.P16a.SharpEquivalent
import KiwiLean.P16a.QuantileEquivalent
import KiwiLean.P16a.LogEquivalent
import KiwiLean.P16a.Uniform
import KiwiLean.P16a.Moderate
import KiwiLean.P16a.Lower
import KiwiLean.P16a.Middle

/-! # Global estimates for the Erdős–Straus prime-support problem

The witness size in `f` is uniform in the choice of the family. The statement
allows arbitrary variation of the positive excess on subpolynomial scales. -/
namespace KiwiLean.P16a
open Filter Real Topology
open scoped Nat.Prime

variable {θ : ℝ} {t : ℕ → ℕ}

/-- The full range, including the endpoints, with just the eventual strict
upper bound on the size of the family. -/
theorem exponent (ht : Growth t θ) (hz : θ ≤ 1) (hk : ∀ᶠ n in atTop, π n + t n < n) :
    Growth (fun n ↦ f (π n + t n) n) (B θ) := by
  rcases le_or_gt θ (1/3) with ha|ha
  · exact small_excess ht ha
  apply growth_of_upper ht hk
  intro b hb
  rcases le_or_gt θ (1/2) with hh|hh
  · obtain ⟨c,hc,hc'⟩ := exists_between (lt_min hb ((B_lt_half ha).trans (by norm_num : (1:ℝ)/2 < 1)))
    obtain ⟨hcb,hc₁⟩ := lt_min_iff.mp hc'
    filter_upwards [middle_excess_upper ht ha hh hc hc₁, eventually_ge_atTop 1] with n hn hn'
    exact hn.trans (Nat.floor_mono (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn') hcb.le))
  · rw [B_eq_D (by linarith)] at hb
    exact high_excess_upper ht hh hz hb

/-- Erdős 983(ii), polynomial exponents for k=π(n)+t(n) with k=o(n). -/
theorem prime_support_exponent (ht : Growth t θ) (hz : θ ≤ 1)
    (hk : Tendsto (fun n : ℕ ↦ ((π n + t n : ℕ) : ℝ) / n) atTop (𝓝 0)) :
    Growth (fun n ↦ f (π n + t n) n) (B θ) := by
  apply exponent ht hz
  filter_upwards [hk.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with n h hn
  exact_mod_cast (div_lt_one (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mp h

open Asymptotics in
/-- Uniform logarithmic control gives the equivalent above the transition scale. -/
theorem moderate_equivalent
    {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ π n + t n < n)
    (hlo : (fun n : ℕ => √(log n * log (log n))) =o[atTop]
      (fun n => log ((n:ℝ) / t n)))
    (hhi : (fun n : ℕ => log ((n:ℝ) / t n)) =o[atTop] (fun n => log n)) :
    (fun n : ℕ => log (f (π n + t n) n)) ~[atTop]
      (fun n => log ((n:ℝ) / t n)^2 / (4 * log n)) :=
  moderate_equivalent_of_uniform_log uniform_log ht hlo hhi

#print axioms prime_support_log
#print axioms log_equivalent
#print axioms quantile
#print axioms quantile_equivalent
#print axioms le_omegaQuantile
#print axioms sharp_equivalent
#print axioms sharp_error
#print axioms dense_equivalent
#print axioms transition_equivalent
#print axioms transition_upper
#print axioms alteration_branch
#print axioms global_lower
#print axioms global_lower_uniform
#print axioms tilted_upper
#print axioms tilted_compare
#print axioms global_subcritical
#print axioms crossover_upper
#print axioms forest_excess
#print axioms global_upper_uniform
#print axioms global_approximation
#print axioms within_log_f
#print axioms uniform_log
#print axioms moderate_equivalent
#print axioms prime_support_exponent
#print axioms exponent
#print axioms B_piecewise
#print axioms D_eq_term_iff
#print axioms B_eq_chain
#print axioms B_eq_three

end KiwiLean.P16a
