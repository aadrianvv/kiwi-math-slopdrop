import KiwiLean.R411.FractionalJet
import KiwiLean.R411.KernelDerivatives

/-! # Construction of the actual fractional test

The filtered kernel is a finite sum of exponentials with new coefficients.
This realizes every ordinary derivative by the corresponding filtered jet,
and in particular gives the numerator of (18).
-/

namespace KiwiLean.R411

open MeasureTheory Set Real Filter
open scoped Topology

variable {n : ℕ} {r c : Fin n → ℂ} {z : ℝ}

theorem fractionalWeight_bound (hz : 0 < z) {y : ℝ} (hy : 0 < y) :
    ‖fractionalWeight z y‖ ≤ 2 / √π * (1 + 1/z) := by
  have he : Real.exp (-z*y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hy.le)
  have hy' : y * Real.exp (-z*y) ≤ 1/z := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (Real.exp_pos _) hz).mpr
    linarith [Real.add_one_le_exp (z*y)]
  have hs : √y ≤ 1+y := by nlinarith [Real.sq_sqrt hy.le, sq_nonneg (√y - 1)]
  unfold fractionalWeight
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.sqrt_div hy.le,
    ← mul_div_assoc, mul_div_right_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans (by
    rw [one_add_mul]; exact add_le_add he hy')

private theorem weighted_exponential {w : ℂ} (hw : w.re < 0) (hz : 0 < z) :
    IntegrableOn (fun y : ℝ => (fractionalWeight z y : ℂ) * Complex.exp (w*y)) (Ioi 0) := by
  refine ((integrableOn_exp_mul_complex_Ioi hw 0).norm.const_mul
    (2 / √π * (1 + 1/z))).mono' (Continuous.aestronglyMeasurable
      (by unfold fractionalWeight; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (fractionalWeight_bound hz hy) (norm_nonneg _)

/-- The filtered coefficients for the fractional test. -/
noncomputable def fractionalCoeff (r c : Fin n → ℂ) (z : ℝ) (i : Fin n) : ℂ :=
  c i * ∫ y in Ioi (0 : ℝ), (fractionalWeight z y : ℂ) * Complex.exp (r i * y)

/-- Every ordinary derivative of the filtered sum is obtained by filtering
the corresponding derivative of the fundamental solution. -/
theorem fractionalCoeff_integral (hr : ∀ i, (r i).re < 0) (hz : 0 < z)
    (j : ℕ) (t : ℝ) :
    expFamily r (fractionalCoeff r c z) j t =
      ∫ y in Ioi (0 : ℝ), fractionalWeight z y * expFamily r c j (t+y) := by
  let F := fun (i : Fin n) (y : ℝ) =>
    (c i * r i ^ j * Complex.exp (r i * t)) *
      ((fractionalWeight z y : ℂ) * Complex.exp (r i * y))
  have hi (i : Fin n) : IntegrableOn (F i) (Ioi 0) :=
    (weighted_exponential (hr i) hz).const_mul _
  have he (y : ℝ) : fractionalWeight z y * expFamily r c j (t+y) =
      ∑ i, (F i y).re := by
    rw [expFamily, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hs (a : ℝ) (b : ℂ) : a * b.re = ((a : ℂ) * b).re := by simp
    rw [hs, Complex.ofReal_add, mul_add, Complex.exp_add]
    unfold F
    congr 1
    ring
  simp_rw [he]
  rw [integral_finsetSum (f := fun i y => (F i y).re) _ (fun i _ => (hi i).re)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have href : (∫ y in Ioi (0 : ℝ), (F i y).re) = (∫ y in Ioi (0 : ℝ), F i y).re :=
    integral_re (hi i)
  rw [href]
  unfold F fractionalCoeff
  rw [integral_const_mul]
  congr 1
  ring

/-- The actual half-line test. -/
noncomputable def fractionalTest (g : ℕ → ℝ → ℝ) (n : ℕ) (z t : ℝ) :=
  ∫ y in Ioi (0 : ℝ), fractionalWeight z y * g n (t+y)

theorem fractionalTest_deriv (hr : ∀ i, (r i).re < 0) (hz : 0 < z) (j : ℕ) :
    iteratedDeriv j (fractionalTest (expFamily r c) n z) =
      expFamily r (fractionalCoeff r c z) (n+j) := by
  induction j with
  | zero =>
    rw [iteratedDeriv_zero]
    exact funext fun t => (fractionalCoeff_integral hr hz n t).symm
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, ← Nat.add_assoc]
    exact funext fun x => (expFamily_step _ _ _ x).deriv

theorem fractionalTest_smooth (hr : ∀ i, (r i).re < 0) (hz : 0 < z) :
    ContDiff ℝ n (fractionalTest (expFamily r c) n z) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  constructor
  · intro j _
    rw [fractionalTest_deriv hr hz]
    exact continuous_iff_continuousAt.mpr fun x => (expFamily_step _ _ _ x).continuousAt
  · intro j _
    rw [fractionalTest_deriv hr hz]
    exact fun x => (expFamily_step _ _ _ x).differentiableAt

theorem fractionalTest_lower (hr : ∀ i, (r i).re < 0)
    (hg : FundamentalSolution n (expFamily r c)) {i : ℕ} (hi : i+2 < n) (hz : 0 < z) :
    let R := coeff n i / coeff n (i+1)
    let S := coeff n (i+1) / coeff n (i+2)
    let Δ := z*(S-R)/(1+z*S)
    √R * (1-4*√Δ/π) / (1+z*R)^(3/2 : ℝ) ≤
      |iteratedDeriv (i+1) (fractionalTest (expFamily r c) n z) 0| / coeff n (i+1) := by
  obtain ⟨h, h0, hs⟩ := hg.modes
  have hj : i+1 < n := by omega
  have he : (∫ y in Ioi (0 : ℝ), fractionalWeight z y * h (i+1) y) =
      (-1)^(i+1+1) * iteratedDeriv (i+1) (fractionalTest (expFamily r c) n z) 0 := by
    rw [fractionalTest_deriv hr hz, fractionalCoeff_integral hr hz, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [hs.eq_derivatives (expFamily_step _ _) h0 hj hy, zero_add, mul_left_comm]
  apply le_trans (hs.fractional_test hi hz)
  apply div_le_div_of_nonneg_right _ (coeff_pos hj.le).le
  apply le_trans (le_abs_self _)
  rw [he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

#print axioms fractionalTest_smooth
#print axioms fractionalTest_lower

end KiwiLean.R411
