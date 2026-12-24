import KiwiLean.R411.KernelExistence

/-! # The extremal kernel and its unsigned derivatives

The explicit spectrum implies `G^(2n) = (-1)^(n+1) G`. Uniqueness of
derivatives on the open half-line identifies the signed hierarchy with
ordinary derivatives of this very solution, including in the integral
lower bound used for the first test.
-/

namespace KiwiLean.R411

open Complex MeasureTheory Set Filter
open scoped Topology

variable {n : ℕ}

theorem stableRoot_pow (hn : 0 < n) (j : ℕ) :
    stableRoot n j ^ (2*n) = (-1 : ℂ)^(n+1) := by
  have ha : ((2*n : ℕ) : ℂ) * ((ang n (2*j+1) : ℂ) * I) =
      ((2*j+1 : ℕ) : ℂ) * (Real.pi * I) := by
    have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold ang
    push_cast
    field_simp
  rw [stableRoot_exp, mul_pow, pow_mul, Complex.I_sq, ← Complex.exp_nat_mul, ha,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I, pow_succ (-1 : ℂ) (2*j), pow_mul,
    neg_one_sq, one_pow, one_mul, pow_succ]

theorem expFamily_period (hn : 0 < n) (c : Fin n → ℂ) (j : ℕ) (x : ℝ) :
    expFamily (fun i => stableRoot n i.val) c (j+2*n) x =
      (-1)^(n+1) * expFamily (fun i => stableRoot n i.val) c j x := by
  rw [expFamily, expFamily, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add, stableRoot_pow hn]
  have he (z : ℂ) : ((-1 : ℂ)^(n+1) * z).re = (-1 : ℝ)^(n+1) * z.re := by
    simpa using (show ((((-1 : ℝ)^(n+1) : ℝ) : ℂ) * z).re =
      (-1 : ℝ)^(n+1) * z.re by rw [Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero])
  rw [← he]
  congr 1
  ring

/-- An entire real chain with the signed `2n`-step periodicity and all
initial values of the normalized fundamental solution. -/
theorem exists_kernel_derivatives (hn : 0 < n) :
    ∃ g, FundamentalSolution n g ∧
      (∀ j x, HasDerivAt (g j) (g (j+1) x) x) ∧
      ∀ j x, g (j+2*n) x = (-1)^(n+1) * g j x := by
  obtain ⟨c, hc⟩ := exists_expFamily hn
  exact ⟨_, hc, expFamily_step _ _, expFamily_period hn c⟩

/-- Identification of any signed mode chain from the same initial function. -/
theorem SignedModes.eq_derivatives {g h : ℕ → ℝ → ℝ}
    (hs : SignedModes n h) (hd : ∀ j x, HasDerivAt (g j) (g (j+1) x) x)
    (h0 : h 0 = -g n) {i : ℕ} (hi : i < n) {x : ℝ} (hx : 0 < x) :
    h i x = (-1)^(i+1) * g (n+i) x := by
  induction i generalizing x with
  | zero => simp [h0]
  | succ i ih =>
    have hstep := hs.step i hi x hx
    have he : -h (i+1) x = (-1)^(i+1) * g (n+i+1) x := by
      apply hstep.unique
      apply ((hd (n+i) x).const_mul ((-1 : ℝ)^(i+1))).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih (by omega) hy
    rw [← Nat.add_assoc, pow_succ (-1 : ℝ) (i+1)]
    linarith only [he]

/-- The first-test integral lower bound on actual ordinary derivatives,
with the `n`-th derivative of the test kernel determined by the same `G`. -/
theorem exists_kernel_first_test (hn : 0 < n) :
    ∃ g, FundamentalSolution n g ∧
      (∀ j x, HasDerivAt (g j) (g (j+1) x) x) ∧
      (∀ x, g (n+n) x = (-1)^(n+1) * g 0 x) ∧
      ∀ i : ℕ, i+2 < n →
        let R := coeff n i / coeff n (i+1)
        let S := coeff n (i+1) / coeff n (i+2)
        ∃ z ∈ Ioo (1 / (2*R)) (2/R),
          1.44 * (1 / (1 + S / (2*R)) - 1/3) ≤
            2 * |∫ y in Ioi (0 : ℝ), z*y*Real.exp (-z*y) * g (n+(i+1)) y| /
              coeff n (i+1) := by
  obtain ⟨g, hg, hd, hp⟩ := exists_kernel_derivatives hn
  obtain ⟨h, h0, hs, hb⟩ := hg.first_test_bound
  refine ⟨g, hg, hd, fun x => ?_, fun i hi => ?_⟩
  · simpa only [zero_add, two_mul] using hp 0 x
  · obtain ⟨z, hz, he⟩ := hb i hi
    refine ⟨z, hz, ?_⟩
    have hi' : i+1 < n := by omega
    have heq : (∫ y in Ioi (0 : ℝ), z*y*Real.exp (-z*y) * h (i+1) y) =
        (-1)^(i+1+1) * ∫ y in Ioi (0 : ℝ), z*y*Real.exp (-z*y) * g (n+(i+1)) y := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [hs.eq_derivatives hd h0 hi' hy, mul_left_comm]
    rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at he
    exact he

#print axioms stableRoot_pow
#print axioms exists_kernel_derivatives
#print axioms exists_kernel_first_test

end KiwiLean.R411
