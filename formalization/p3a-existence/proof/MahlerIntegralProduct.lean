import MahlerLeadingEigenvalue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Int.Basic

namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- A rational integral power of an integer base greater than one cannot
have a negative exponent. -/
theorem integral_complex_zpow_exponent_nonneg {b : ℕ} (hb : 1 < b) (e : ℤ)
    (h : IsIntegral ℤ ((b : ℂ)^e)) : 0 ≤ e := by
  have hh : (algebraMap ℚ ℂ) ((b : ℚ)^e) = (b : ℂ)^e := by
    rw [map_zpow₀,map_natCast]
  have H : IsIntegral ℤ ((b : ℚ)^e) := isIntegral_algebraMap_iff.mp (hh.symm ▸ h)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp H
  change (z : ℚ) = (b : ℚ)^e at hz
  have hbase : 1 < (b : ℚ) := by exact_mod_cast hb
  by_contra! hn
  have hlt : (b : ℚ)^e < (b : ℚ)^(0 : ℤ) := zpow_lt_zpow_right₀ hbase hn
  rw [←hz,zpow_zero] at hlt
  have hp : (0 : ℚ) < (z : ℚ) := hz.symm ▸ zpow_pos (zero_lt_one.trans hbase) _
  exact (not_lt_of_ge (show (1 : ℤ) ≤ z by
    have Hpos : 0 < z := by exact_mod_cast hp
    omega)) (by exact_mod_cast hlt)

/-- The weighted product of integral state multipliers can only have
exponent 0 or 1. This avoids passage to a number-field norm. -/
theorem integral_mahler_product_exponent {ι : Type*} [Fintype ι] [Nonempty ι]
    {β : ℕ} (hβ : 1 < β) (u : ι → ℂ) (e : ℤ)
    (hint : ∀ i, IsIntegral ℤ (u i))
    (hbound : ∀ i, ‖u i‖ ≤ (β : ℝ) ^ ((Fintype.card ι : ℝ)⁻¹))
    (hprod : (∏ i, u i) = (β : ℂ)^e) :
    e = 0 ∨ e = 1 := by
  have H : IsIntegral ℤ (∏ i, u i) := IsIntegral.prod _ fun i _ => hint i
  rw [hprod] at H
  have hp := integral_complex_zpow_exponent_nonneg hβ e H
  have hnorm : ‖∏ i, u i‖ ≤ (β : ℝ) := by
    rw [norm_prod]
    have hb (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) := hbound i
    have H := Finset.prod_le_prod₀ (fun i _ => norm_nonneg (u i)) hb
    simp only [Finset.prod_const, Finset.card_univ] at H
    have hβr : 0 ≤ (β : ℝ) := by positivity
    rw [←Real.rpow_natCast, ←Real.rpow_mul hβr, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero :
      (Fintype.card ι : ℝ) ≠ 0), Real.rpow_one] at H
    exact H
  rw [hprod, norm_zpow, Complex.norm_natCast] at hnorm
  have hreal : 1 < (β : ℝ) := by exact_mod_cast hβ
  have hlu : e ≤ 1 := by
    apply (zpow_le_zpow_iff_right₀ hreal).mp
    simpa only [zpow_one] using hnorm
  omega

#print axioms integral_mahler_product_exponent
end KiwiLean.P3a
