module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact logarithmic terms in the radius-23 Goldberg majorant

For a mark a of modulus ≤2, the analytic logarithm of
1−conj(a) z/23² has the required continuous boundary data and
elementary first and second derivative caps on |z|≤1. The
principal branch is safe even on the whole closed radius-23 disk.
-/

namespace KiwiLean.R400.FixedMajorantLogPulse

open Complex Set Metric
open scoped ComplexConjugate
noncomputable section

def logScale (a : ℂ) : ℂ := conj a / 529

def logArg (a z : ℂ) : ℂ := 1 - logScale a * z

def logPulse (a z : ℂ) : ℂ := Complex.log (logArg a z)

def logFirst (a z : ℂ) : ℂ := -(logScale a) / logArg a z

def logSecond (a z : ℂ) : ℂ := -(logScale a)^2 / (logArg a z)^2

theorem norm_logScale (a : ℂ) : ‖logScale a‖ = ‖a‖ / 529 := by
  rw [logScale, norm_div, Complex.norm_conj]
  norm_num

private theorem logArg_deriv (a z : ℂ) : HasDerivAt (logArg a) (-logScale a) z := by
  change HasDerivAt (fun w => 1 - logScale a*w) (-logScale a) z
  simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul (logScale a)).const_sub 1

theorem logArg_re_pos {a z : ℂ} (aSmall : ‖a‖ ≤ 2) (zInside : ‖z‖ ≤ 23) :
    0 < (logArg a z).re := by
  rw [logArg, Complex.sub_re, Complex.one_re]
  have k0 := norm_nonneg (logScale a)
  have k : ‖logScale a‖ ≤ 2/529 := by rw [norm_logScale]; gcongr
  have bound : (logScale a*z).re ≤ (2/529)*23 := by
    calc
      _ ≤ ‖logScale a*z‖ := Complex.re_le_norm _
      _ = ‖logScale a‖ * ‖z‖ := norm_mul _ _
      _ ≤ _ := mul_le_mul k zInside (norm_nonneg _) (by norm_num)
  linarith

private theorem logArg_ne_zero {a z : ℂ} (aSmall : ‖a‖ ≤ 2) (zInside : ‖z‖ ≤ 23) :
    logArg a z ≠ 0 := by
  intro e
  have q := logArg_re_pos aSmall zInside
  rw [e, Complex.zero_re] at q
  exact (lt_irrefl _ q)

theorem logPulse_hasDerivAt {a z : ℂ} (aSmall : ‖a‖ ≤ 2) (zInside : ‖z‖ ≤ 23) :
    HasDerivAt (logPulse a) (logFirst a z) z :=
  (logArg_deriv a z).clog (Complex.mem_slitPlane_iff.2 (Or.inl (logArg_re_pos aSmall zInside)))

theorem logFirst_hasDerivAt {a z : ℂ} (aSmall : ‖a‖ ≤ 2) (zInside : ‖z‖ ≤ 23) :
    HasDerivAt (logFirst a) (logSecond a z) z := by
  apply ((hasDerivAt_const z (-logScale a)).div (logArg_deriv a z)
    (logArg_ne_zero aSmall zInside)).congr_deriv
  simp [logSecond, pow_two]

theorem logPulse_zero (a : ℂ) : logPulse a 0 = 0 := by simp [logPulse, logArg]

theorem logPulse_continuous_closedDisk {a : ℂ} (aSmall : ‖a‖ ≤ 2) :
    ContinuousOn (logPulse a) (closedBall (0:ℂ) 23) :=
  fun _z hz => (logPulse_hasDerivAt aSmall
    (by simpa only [mem_closedBall, dist_zero_right] using hz)).continuousAt.continuousWithinAt

private theorem logArg_norm_lower {a z : ℂ} {m : ℝ} (aSmall : ‖a‖ ≤ m) (zSmall : ‖z‖ ≤ 1) :
    1 - m/529 ≤ ‖logArg a z‖ := by
  have diff := norm_sub_norm_le (1:ℂ) (logScale a*z)
  rw [norm_one, norm_mul] at diff
  have k : ‖logScale a‖ ≤ m/529 := by rw [norm_logScale]; gcongr
  have prod : ‖logScale a‖ * ‖z‖ ≤ m/529 := by
    simpa only [mul_one] using mul_le_mul k zSmall (norm_nonneg _) (by linarith [norm_nonneg a])
  unfold logArg
  linarith

theorem logFirst_norm_le {a z : ℂ} {m : ℝ} (aSmall : ‖a‖ ≤ m) (mSmall : m ≤ 2)
    (zSmall : ‖z‖ ≤ 1) : ‖logFirst a z‖ ≤ m/(529-m) := by
  have lower := logArg_norm_lower aSmall zSmall
  have pos : 0 < 1-m/529 := by linarith
  have nm : 0 ≤ m := (norm_nonneg a).trans aSmall
  have k : ‖logScale a‖ ≤ m/529 := by rw [norm_logScale]; gcongr
  rw [logFirst, norm_div, norm_neg]
  calc
    _ ≤ (m/529)/(1-m/529) := by gcongr
    _ = _ := by field_simp

theorem logSecond_half_norm_le {a z : ℂ} {m : ℝ} (aSmall : ‖a‖ ≤ m) (mSmall : m ≤ 2)
    (zSmall : ‖z‖ ≤ 1) : ‖logSecond a z‖/2 ≤ m^2/(2*(529-m)^2) := by
  have lower := logArg_norm_lower aSmall zSmall
  have pos : 0 < 1-m/529 := by linarith
  have nm : 0 ≤ m := (norm_nonneg a).trans aSmall
  have k : ‖logScale a‖ ≤ m/529 := by rw [norm_logScale]; gcongr
  rw [logSecond, norm_div, norm_pow, norm_neg, norm_pow]
  calc
    _ ≤ ((m/529)^2/(1-m/529)^2)/2 := by gcongr
    _ = _ := by field_simp

/-- On the circle, the mark log is exactly the original real
relative-distance data, expressed as log|1−a/z|. -/
theorem logPulse_re_on_circle (a : ℂ) {z : ℂ} (circle : ‖z‖ = 23) :
    (logPulse a z).re = Real.log ‖1-a/z‖ := by
  have nzc : conj z ≠ 0 := norm_pos_iff.mp (by rw [Complex.norm_conj, circle]; norm_num)
  have prod : z*conj z = 529 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, circle]
    norm_num
  have rz : (conj z)⁻¹ = z/529 := by
    apply (mul_right_cancel₀ nzc)
    rw [inv_mul_cancel₀ nzc, div_mul_eq_mul_div, prod]
    norm_num
  have identity : logArg a z = conj (1-a/z) := by
    rw [map_sub, map_one, div_eq_mul_inv a z, map_mul, map_inv₀, rz, logArg, logScale]
    ring
  rw [logPulse, Complex.log_re, identity, Complex.norm_conj]

end
end KiwiLean.R400.FixedMajorantLogPulse
