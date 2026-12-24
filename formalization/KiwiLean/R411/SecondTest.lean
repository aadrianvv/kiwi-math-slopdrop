import KiwiLean.R411.StationaryChord
import KiwiLean.R411.PhaseMonotonicity
import KiwiLean.R411.FractionalUniform
import KiwiLean.R411.KernelPhase

/-! # The fractional Karlin test before final dilation

The two norm bounds and the lower jet estimate hold for a single
smooth function. This closes the phase argument using the derivative
of the actual unwrapped argument of the kernel denominator. -/

namespace KiwiLean.R411
open Real Set KiwiLean.R411.Oscillation

theorem spectral_oscillation {n : ℕ} {φ : ℝ → ℝ} {z : ℝ}
    (hn : 11 ≤ n) (hz : 0 < z) (hp : 0 < 2*(n:ℝ)/π - 1.5*z)
    (der : ∀ y, HasDerivAt φ (spectralSlope n (y^2)) y) :
    FractionalOscillation n z φ := by
  intro t ht b hb cut
  let v (x : ℝ) := spectralSlope n (x^2) - 1.5*z/(1+(z*x)^2)
  have np : 11 ≤ (n:ℝ) := by exact_mod_cast hn
  have cap : 0 ≤ 1 - 2/(n:ℝ) := sub_nonneg.mpr
    ((div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr (by linarith))
  have mem {x : ℝ} (hx : x ∈ Ioc 0 b) : x^2 ∈ Icc 0 (1-2/(n:ℝ)) := by
    refine ⟨sq_nonneg _,?_⟩
    exact (pow_le_pow_left₀ hx.1.le (hx.2.trans cut) 2).trans_eq (sq_sqrt cap)
  apply oscillation_bound (φ := fun x => φ x - 1.5*arctan (z*x)) (v := v) hb hp ht
  · intro x _
    unfold v
    convert (der x).sub ((((hasDerivAt_id' x).const_mul z).arctan).const_mul (1.5:ℝ)) using 1
    ring
  · intro x hx y hy le
    have H := spectralSlope_mono n (mem hx) (mem hy) (pow_le_pow_left₀ hx.1.le le 2)
    have G := div_le_div_of_nonneg_left (show 0 ≤ 1.5*z by positivity)
      (by positivity : 0 < 1+(z*x)^2) (add_le_add_right
        (pow_le_pow_left₀ (mul_nonneg hz.le hx.1.le) (mul_le_mul_of_nonneg_left le hz.le) 2) 1)
    unfold v
    linarith only [H,G]
  · intro x hx
    have L := (spectralSlope_zero (by omega : 0 < n)).trans
      (spectralSlope_mono n ⟨le_rfl,cap⟩ (mem hx) (sq_nonneg x))
    exact sub_le_sub L (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))

theorem exists_bounded_fractional_test {n i : ℕ} {z : ℝ}
    (hn : 11 ≤ n) (hi : i+2 < n) (hz : 0 < z) (hp : 0 < 2*(n:ℝ)/π - 1.5*z) :
    let R := coeff n i / coeff n (i+1)
    let S := coeff n (i+1) / coeff n (i+2)
    let Δ := z*(S-R)/(1+z*S)
    ∃ f : ℝ → ℝ, ContDiff ℝ n f ∧ (∀ t : ℝ, 0 ≤ t → |f t| ≤ fractionalF n z) ∧
      (∀ t : ℝ, 0 ≤ t → |iteratedDeriv n f t| ≤ fractionalG n z) ∧
      √R * (1-4*√Δ/π) / (1+z*R)^(3/2 : ℝ) ≤
        |iteratedDeriv (i+1) f 0| / coeff n (i+1) := by
  obtain ⟨φ,hφ,der⟩ := exists_spectralPhase (by omega : 0 < n)
  exact exists_fractional_test_of_oscillation hn hi hz hφ (spectral_oscillation hn hz hp der)

#print axioms spectral_oscillation
#print axioms exists_bounded_fractional_test
end KiwiLean.R411
