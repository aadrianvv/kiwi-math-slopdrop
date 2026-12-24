import KiwiLean.R411.SpectralArgument

/-! # Exact phase derivative on the imaginary axis

A terminating geometric expansion of each simple pole reduces the real
logarithmic derivative to finite sine sums. Telescoping cosines cancel
all odd powers of the frequency and give the cosecant coefficients.
-/

namespace KiwiLean.R411

open Complex Real Finset KiwiLean.R411.Oscillation

variable {n : ℕ}

private theorem pole_expansion (hn : 0 < n) (j : Fin n) (y : ℝ) :
    (1+(y^2)^n) * ((I*y-stableRoot n j.val)⁻¹).re =
      ∑ k ∈ range (2*n), Real.sin ((k+1 : ℝ) * ang n (2*j.val+1)) * y^k := by
  let a := ang n (2*j.val+1)
  let r := stableRoot n j.val
  let w := Complex.exp (-(a : ℂ)*I)
  have he : r*w = I := by
    unfold r w a
    rw [stableRoot_exp, mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel,
      Complex.exp_zero, mul_one]
  have hw : w^(2*n) = -1 := by
    have hh := congrArg (fun x : ℂ => x^(2*n)) he
    change (r*w)^(2*n) = I^(2*n) at hh
    unfold r at hh
    rw [mul_pow, stableRoot_pow hn, pow_mul I, I_sq, pow_succ (-1 : ℂ)] at hh
    apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0))
    linear_combination -hh
  have hr : I*y-r ≠ 0 := by
    have h : 0 < (I*y-r).re := by simpa [r] using stableRoot_re_neg j.isLt
    intro e
    simp [e] at h
  have h1 : (I*y-r)*(I*w) = 1 - y*w := by
    calc
      _ = I^2 * (y*w) - I*(r*w) := by ring
      _ = _ := by rw [he, I_sq, I_mul_I]; ring
  have hid : (1+((y : ℂ)^2)^n) * (I*y-r)⁻¹ =
      ∑ k ∈ range (2*n), I*w*(y*w)^k := by
    rw [← Finset.mul_sum]
    apply mul_left_cancel₀ hr
    rw [← mul_assoc, mul_comm (I*(y : ℂ)-r), mul_assoc,
      mul_inv_cancel₀ hr, mul_one, ← mul_assoc, h1, mul_neg_geom_sum,
      mul_pow, hw, pow_mul]
    ring
  have hre := congrArg Complex.re hid
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.mul_re (_ : ℝ), ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.re_sum] at hre
  apply hre.trans
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, show I*w*((y : ℂ)^k*w^k) = I*w^(k+1)*((y^k : ℝ) : ℂ) by
    rw [ofReal_pow, pow_succ]; ring]
  unfold w
  rw [← Complex.exp_nat_mul,
    show ((k+1 : ℕ) : ℂ) * (-(a : ℂ)*I) = (((-((k+1 : ℝ)*a)) : ℝ) : ℂ)*I by push_cast; ring,
    Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, Complex.I_mul_re,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]

private theorem angle_sine_sum (hn : 0 < n) {k : ℕ} (hk : k < 2*n) :
    (∑ j : Fin n, Real.sin ((k+1 : ℝ)*ang n (2*j.val+1))) =
      (1-(-1 : ℝ)^(k+1)) / (2 * Real.sin (ang n (k+1))) := by
  let a := ang n (k+1)
  have ha : (2*(n : ℝ))*a = ((k+1 : ℕ) : ℝ)*π := by
    have hn' : 0 < (n : ℝ) := by positivity
    unfold a ang
    field_simp
  have step (j : ℕ) :
      Real.sin ((k+1 : ℝ)*ang n (2*j+1)) * (2 * Real.sin a) =
      Real.cos (2*j*a) - Real.cos (2*(j+1 : ℕ)*a) := by
    have he : (k+1 : ℝ)*ang n (2*j+1) = (2*j+1 : ℝ)*a := by
      unfold a ang
      push_cast
      ring
    rw [he, show 2*j*a = (2*j+1 : ℝ)*a - a by ring,
      show 2*(j+1 : ℕ)*a = (2*j+1 : ℝ)*a + a by push_cast; ring,
      Real.cos_sub, Real.cos_add]
    ring
  by_cases h : k+1 = 2*n
  · have hh : a = π := by
      rw [h, Nat.cast_mul, Nat.cast_ofNat] at ha
      exact mul_left_cancel₀ (by positivity : 2*(n : ℝ) ≠ 0) ha
    change _ = _ / (2 * Real.sin a)
    rw [hh, Real.sin_pi, mul_zero, div_zero]
    apply Finset.sum_eq_zero
    intro i _
    rw [show (k+1 : ℝ)*ang n (2*i.val+1) = ((2*i.val+1 : ℕ) : ℝ)*π by
      rw [← hh]; unfold a ang; push_cast; ring, Real.sin_nat_mul_pi]
  have ha' : 0 < a ∧ a < π := by
    constructor
    · unfold a ang; positivity
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*(n : ℝ))).mp
    rw [ha]
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    exact_mod_cast (show k+1 < 2*n by omega)
  apply (eq_div_iff (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi ha'.1 ha'.2)).ne').mpr
  rw [Fin.sum_univ_eq_sum_range (fun j => Real.sin ((k+1 : ℝ)*ang n (2*j+1))), Finset.sum_mul]
  simp_rw [step]
  rw [Finset.sum_range_sub' (fun j : ℕ => Real.cos (2*j*a)), ha, Real.cos_nat_mul_pi]
  simp

private theorem sum_pairs (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range (2*n), f k) = ∑ j ∈ range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

theorem spectralArgument_derivative (hn : 0 < n) (y : ℝ) :
    HasDerivAt (spectralArgument n)
      ((∑ i ∈ range n, (Real.sin (ang n (2*i+1)))⁻¹ * (y^2)^i) / (1 + (y^2)^n)) y := by
  have he : (∑ j : Fin n, ((I*y-stableRoot n j.val)⁻¹).re) =
      (∑ i ∈ range n, (Real.sin (ang n (2*i+1)))⁻¹ * (y^2)^i) / (1 + (y^2)^n) := by
    apply (eq_div_iff (by positivity)).mpr
    rw [mul_comm, Finset.mul_sum]
    simp_rw [pole_expansion hn]
    rw [Finset.sum_comm, sum_pairs]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [← Finset.sum_mul, ← Finset.sum_mul,
      angle_sine_sum hn (show 2*i < 2*n by omega),
      angle_sine_sum hn (show 2*i+1 < 2*n by omega), pow_succ (-1 : ℝ) (2*i+1),
      pow_succ (-1 : ℝ) (2*i), pow_mul (-1 : ℝ), neg_one_sq, one_pow, pow_mul y]
    ring
  rw [← he]
  exact spectralArgument_hasDerivAt n y

theorem exists_spectralPhase (hn : 0 < n) :
    ∃ φ : ℝ → ℝ, (∀ y : ℝ, 0 < y → complexDenom n (Complex.I*y) =
      (‖complexDenom n (Complex.I*y)‖ : ℂ) * wave (φ y)) ∧
      ∀ y : ℝ, HasDerivAt φ ((∑ i ∈ Finset.range n,
        (Real.sin (ang n (2*i+1)))⁻¹ * (y^2)^i) / (1 + (y^2)^n)) y :=
  ⟨spectralArgument n, fun y _ => spectralArgument_polar n y, spectralArgument_derivative hn⟩

#print axioms exists_spectralPhase

end KiwiLean.R411
