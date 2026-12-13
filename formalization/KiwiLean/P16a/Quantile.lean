module
public import KiwiLean.P16a.QuantileLower
public import KiwiLean.P16a.QuantileUpper
public import KiwiLean.P16a.QuantileSupply
public import KiwiLean.P16a.QuantileSupplyTypical

@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real
open scoped Nat.Prime

/-- Uniform two-sided estimate at the t-th largest value of ω, including ties. -/
theorem quantile {C η : ℝ} (hc : 0 < C) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (n:ℝ)/(log n)^C ≤ t → (t:ℝ) ≤ (1-η)*n →
      let r := omegaQuantile n t
      r - 1 ≤ f (π n+t) n ∧ f (π n+t) n ≤ r+1+Nat.clog 2 (4*r) := by
  let K := 4*(C+1)
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨D,hD,hgap⟩ := quantile_supply (show 0 < K+1 by positivity)
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hgap,quantile_lower hD,quantile_upper hk hD,quantile_bound (C := C),
    quantile_typical hη (by norm_num : (0:ℝ) < 1/2) (by norm_num),
    hL.eventually_gt_atTop 0,(tendsto_log_atTop.comp hL).eventually_ge_atTop 4,
    eventually_gt_atTop 0] with n hg hl hu hq hty hL' hJ hn t h₁ h₂
  change 0 < log n at hL'
  change 4 ≤ log (log n) at hJ
  have ht : 1 ≤ t := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h₁)
  have htn : t ≤ n := Nat.cast_le.mp (h₂.trans (by nlinarith [mul_pos hη (Nat.cast_pos.mpr hn : (0:ℝ) < n)]))
  let r := omegaQuantile n t
  rw [show (1-1/2)*log (log n) = log (log n)/2 by ring] at hty
  have hr : log (log n)/2 ≤ (r:ℝ) := quantile_typical_bound ht htn (Nat.cast_le.mp (h₂.trans hty))
  have hr' : (r:ℝ) ≤ K * log (log n) := hq t ht htn h₁
  have hr₂ : 2 ≤ r := by exact_mod_cast (show (2:ℝ) ≤ r by linarith)
  have hrg : ((r+1:ℕ):ℝ) ≤ (K+1)*log (log n) := by push_cast; linarith
  exact ⟨hl r t hr ht ((le_omegaQuantile ht htn).mp le_rfl)
    (hg _ (by omega) ((Nat.cast_le.mpr (by omega : r-1 ≤ r+1)).trans hrg)),
    hu r t hr hr' (quantile_high ht htn) (hg _ (by omega) hrg)⟩

end KiwiLean.P16a
