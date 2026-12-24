import KiwiLean.R411.FilterEnergy

/-! # Single and double resolvent filters on the stable modes

On an exponential mode of exponent `r`, the first filter has multiplier
`1/(z-r)`. Differentiating with respect to the scale gives the second
multiplier `z/(z-r)^2` and the desired relationship between their jets.
-/

namespace KiwiLean.R411

open Complex MeasureTheory Set Filter
open scoped Topology

variable {n : ℕ} {r : Fin n → ℂ} {z : ℝ}

noncomputable def singleFilter (r c : Fin n → ℂ) (z : ℝ) :=
  expFamily r (fun i => c i / (z - r i))

noncomputable def doubleFilter (r c : Fin n → ℂ) (z : ℝ) :=
  expFamily r (fun i => z * c i / (z - r i)^2)

private theorem denom_ne {w : ℂ} (hw : w.re < 0) (hz : 0 < z) : (z : ℂ) - w ≠ 0 := by
  intro h
  have he := congrArg Complex.re (sub_eq_zero.mp h)
  rw [Complex.ofReal_re] at he
  linarith

private theorem scale_real (a : ℝ) (w : ℂ) : a * w.re = ((a : ℂ) * w).re := by
  simp

/-- On every ordinary derivative, the single filter evaluated at the origin
is precisely the half-line Laplace transform. -/
theorem singleFilter_zero (hr : ∀ i, (r i).re < 0) (c : Fin n → ℂ) (hz : 0 < z) (j : ℕ) :
    singleFilter r c z j 0 = halfLaplace (expFamily r c j) z := by
  let f := fun i (y : ℝ) => c i * r i ^ j * Complex.exp ((r i - z) * y)
  have hn (i : Fin n) : (r i - z).re < 0 := by
    rw [Complex.sub_re, Complex.ofReal_re]
    exact sub_neg.mpr ((hr i).trans hz)
  have hi (i : Fin n) : IntegrableOn (f i) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (hn i) 0).const_mul _
  have he (y : ℝ) : Real.exp (-z*y) * expFamily r c j y = ∑ i, (f i y).re := by
    rw [expFamily, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [scale_real, Complex.ofReal_exp]
    unfold f
    rw [sub_mul, sub_eq_add_neg, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_neg,
      neg_mul]
    congr 1
    ring
  unfold halfLaplace
  simp_rw [he]
  rw [integral_finsetSum (f := fun i y => (f i y).re) _ (fun i _ => (hi i).re)]
  unfold singleFilter expFamily
  apply Finset.sum_congr rfl
  intro i _
  have href : (∫ y in Ioi (0 : ℝ), (f i y).re) = (∫ y in Ioi (0 : ℝ), f i y).re :=
    integral_re (hi i)
  rw [href]
  unfold f
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (hn i)]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [← neg_sub (z : ℂ) (r i), neg_div_neg_eq]
  congr 1
  ring

/-- Differentiation in the translation parameter. -/
theorem doubleFilter_step (hr : ∀ i, (r i).re < 0) (c : Fin n → ℂ) (hz : 0 < z)
    (j : ℕ) (t : ℝ) :
    HasDerivAt (doubleFilter r c z j) (z * (doubleFilter r c z j t - singleFilter r c z j t)) t := by
  have he : doubleFilter r c z (j+1) t =
      z * (doubleFilter r c z j t - singleFilter r c z j t) := by
    unfold doubleFilter singleFilter expFamily
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.sub_re, scale_real]
    congr 1
    field_simp [denom_ne (hr i) hz]
    ring
  rw [← he]
  exact expFamily_step _ _ _ _

/-- Differentiation of the single filter at zero in the scale parameter. -/
theorem singleFilter_scale (hr : ∀ i, (r i).re < 0) (c : Fin n → ℂ) (hz : 0 < z)
    (j : ℕ) : -z * deriv (fun u => singleFilter r c u j 0) z = doubleFilter r c z j 0 := by
  let f := fun i (u : ℂ) => c i / (u - r i) * r i ^ j
  let d := fun i => -c i / ((z : ℂ) - r i)^2 * r i ^ j
  have hd (i : Fin n) : HasDerivAt (f i) (d i) (z : ℂ) := by
    have hu := ((hasDerivAt_const (z : ℂ) (c i)).div
      ((hasDerivAt_id' (z : ℂ)).sub_const (r i)) (denom_ne (hr i) hz)).mul_const (r i ^ j)
    simpa [f, d, Pi.div_def] using hu
  have hs : HasDerivAt (fun u => singleFilter r c u j 0) (∑ i, (d i).re) z := by
    simp only [singleFilter, expFamily, ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    exact HasDerivAt.fun_sum (A := fun i (u : ℝ) => (f i u).re)
      (A' := fun i => (d i).re) fun i _ => (hd i).real_of_complex
  rw [hs.deriv, Finset.mul_sum]
  unfold doubleFilter expFamily
  apply Finset.sum_congr rfl
  intro i _
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [scale_real, ofReal_neg]
  unfold d
  congr 1
  ring

#print axioms singleFilter_zero
#print axioms doubleFilter_step
#print axioms singleFilter_scale

end KiwiLean.R411
