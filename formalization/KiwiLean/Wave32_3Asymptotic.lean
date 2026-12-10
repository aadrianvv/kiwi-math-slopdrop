module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Numerical consequences of the sharp two-sided Johnson-triple bounds. -/
public section
namespace KiwiLean.Wave32_3

open Filter
open scoped Topology

/-- The matching integer bounds coincide at every positive multiple of 13. -/
theorem exact_multiples_of_bounds (f : ℕ → ℕ)
    (lo : ∀ n ≥ 6, 8*(n-1) ≤ 13*f n)
    (hi : ∀ n ≥ 6, f n ≤ 8*(n/13)+2*(n%13))
    (q : ℕ) (hq : 0<q) : f (13*q)=8*q := by
  have hn : 6≤13*q := by omega
  have h₁ := lo (13*q) hn
  have h₂ := hi (13*q) hn
  omega

/-- The two-sided integer bounds imply convergence of the real ratios
to the conjectured sharp coefficient. -/
theorem tendsto_ratio_of_bounds (f : ℕ → ℕ)
    (lo : ∀ n ≥ 6, 8*(n-1) ≤ 13*f n)
    (hi : ∀ n ≥ 6, f n ≤ 8*(n/13)+2*(n%13)) :
    Tendsto (fun n : ℕ => (f n:ℝ)/(n:ℝ)) atTop (𝓝 ((8:ℝ)/13)) := by
  have hsmall : Tendsto (fun n : ℕ => (8:ℝ)/13 - 1/(n:ℝ)) atTop (𝓝 ((8:ℝ)/13)) := by
    simpa only [sub_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_sub ((8:ℝ)/13)
  have hbig : Tendsto (fun n : ℕ => (8:ℝ)/13 + 24/(n:ℝ)) atTop (𝓝 ((8:ℝ)/13)) := by
    simpa only [add_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat (24:ℝ)).const_add ((8:ℝ)/13)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hsmall hbig
  · filter_upwards [eventually_ge_atTop (6:ℕ)] with n hn
    have hn' : 0<n := by omega
    have hp : (0:ℝ)<n := Nat.cast_pos.mpr hn'
    have h : (8:ℝ)*((n-1:ℕ):ℝ) ≤ 13*(f n:ℝ) := by exact_mod_cast lo n hn
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at h
    apply (le_div_iff₀ hp).mpr
    rw [sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [h]
  · filter_upwards [eventually_ge_atTop (6:ℕ)] with n hn
    have hn' : 0<n := by omega
    have hp : (0:ℝ)<n := Nat.cast_pos.mpr hn'
    have h : (f n:ℝ) ≤ 8*((n/13:ℕ):ℝ)+2*((n%13:ℕ):ℝ) := by exact_mod_cast hi n hn
    have hq : ((n/13:ℕ):ℝ)*13 ≤ (n:ℝ) := by exact_mod_cast Nat.div_mul_le_self n 13
    have hr : ((n%13:ℕ):ℝ) ≤ 12 := by
      exact_mod_cast (show n%13≤12 by omega)
    apply (div_le_iff₀ hp).mpr
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [h,hq,hr]

#print axioms exact_multiples_of_bounds
#print axioms tendsto_ratio_of_bounds

end KiwiLean.Wave32_3
