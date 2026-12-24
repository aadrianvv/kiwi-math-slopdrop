import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! S0005. Weighted angular Fourier modes on the complex plane.
The direction at the origin is set to zero. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory
set_option autoImplicit false

def harmonic (p : ℕ) (k : ℤ) (z : ℂ) : ℂ :=
  (‖z‖ : ℂ)^p * (z / (‖z‖ : ℂ))^k

theorem measurable_harmonic (p : ℕ) (k : ℤ) : Measurable (harmonic p k) := by
  unfold harmonic
  fun_prop

theorem norm_harmonic (p : ℕ) (k : ℤ) {z : ℂ} (nz : z ≠ 0) :
    ‖harmonic p k z‖ = ‖z‖ ^ p := by
  simp [harmonic,norm_zpow,div_self (norm_ne_zero_iff.mpr nz)]

theorem norm_harmonic_le (p : ℕ) (k : ℤ) (z : ℂ) :
    ‖harmonic p k z‖ ≤ ‖z‖ ^ p := by
  by_cases nz : z = 0
  · subst z
    by_cases h : k = 0
    · simp [harmonic,h]
    simp [harmonic,zero_zpow k h]
  exact (norm_harmonic p k nz).le

theorem harmonic_conj (p : ℕ) (k : ℤ) (z : ℂ) :
    star (harmonic p k z) = harmonic p (-k) z := by
  have inv : star (z / (‖z‖ : ℂ)) = (z / (‖z‖ : ℂ))⁻¹ := by
    by_cases hz : z = 0
    · simp [hz]
    apply eq_inv_of_mul_eq_one_left
    rw [star_div₀,Complex.star_def,Complex.conj_ofReal,div_mul_div_comm,
      Complex.conj_mul',← pow_two]
    have ne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    exact div_self (pow_ne_zero _ ne)
  rw [harmonic,harmonic,star_mul',star_zpow₀,inv,zpow_neg,inv_zpow,
    star_pow,Complex.star_def,Complex.conj_ofReal]

theorem harmonic_mul {p q : ℕ} (a : ℤ) (b : ℤ) {z : ℂ} (nz : z ≠ 0) :
    harmonic p a z * harmonic q b z = harmonic (p+q) (a+b) z := by
  have u : z / (‖z‖ : ℂ) ≠ 0 := div_ne_zero nz (by exact_mod_cast norm_ne_zero_iff.mpr nz)
  rw [harmonic,harmonic,harmonic,pow_add,zpow_add₀ u]
  ring

#print axioms harmonic_mul
#print axioms harmonic_conj
end KiwiLean.S0005
