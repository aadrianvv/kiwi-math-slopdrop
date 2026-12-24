import KiwiLean.R411.KernelSpectrum
import KiwiLean.R411.OscillationChord

/-! # The unwrapped argument of the spectral factor

Interpolation at the stable roots and at zero gives the normalized product.
Each linear factor stays in the open right half-plane on the imaginary
axis, so its argument is a globally differentiable arctangent.
-/

namespace KiwiLean.R411

open Complex Polynomial Real KiwiLean.R411.Oscillation

private theorem stableRoot_ne {n j : ℕ} (hj : j < n) : stableRoot n j ≠ 0 := by
  intro he
  have hh := stableRoot_re_neg hj
  simp [he] at hh

theorem complexDenom_factor (n : ℕ) (z : ℂ) :
    complexDenom n z = ∏ j : Fin n, (z-stableRoot n j.val) / (-stableRoot n j.val) := by
  let r := fun j : Fin n => stableRoot n j.val
  let node := fun i : Option (Fin n) => i.elim (0 : ℂ) r
  have inj : Function.Injective node := by
    rintro (_|i) (_|j) he
    · rfl
    · exact (stableRoot_ne j.isLt he.symm).elim
    · exact (stableRoot_ne i.isLt he).elim
    · rw [stableRoot_injective n he]
  let p : ℂ[X] := ∑ j ∈ Finset.range (n+1), C (coeff n j : ℂ) * X^j
  let q : ℂ[X] := ∏ j, C (-r j)⁻¹ * (X-C (r j))
  have hp (w : ℂ) : p.eval w = complexDenom n w := by
    simp [p, complexDenom, Polynomial.eval_finsetSum]
  have hq (w : ℂ) : q.eval w = ∏ j, (w-r j) / (-r j) := by
    simp [q, Polynomial.eval_prod, div_eq_mul_inv, mul_comm]
  have he : p = q := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ inj
    · intro i
      rw [hp, hq]
      rcases i with _|i
      · change complexDenom n 0 = ∏ j, (0-r j) / (-r j)
        have hr (j : Fin n) : r j ≠ 0 := stableRoot_ne j.isLt
        rw [complexDenom, Finset.sum_range_succ']
        simp [hr]
      · change complexDenom n (stableRoot n i.val) = ∏ j, (r i-r j) / (-r j)
        rw [stableRoot_zero i.isLt]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp)).symm
    · have hp' : p.natDegree ≤ n := by
        refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
        apply le_trans (natDegree_C_mul_le _ _)
        simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hq' : q.natDegree ≤ n := by
        apply le_trans (natDegree_prod_le _ _)
        have hh : (∑ _ : Fin n, (1 : ℕ)) = n := by simp
        refine le_trans (Finset.sum_le_sum ?_) hh.le
        intro j _
        exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C _).le
      simpa using Nat.lt_succ_of_le (max_le hp' hq')
  rw [← hp, he, hq]

private noncomputable def factorArg (w : ℂ) (y : ℝ) :=
  Real.arctan ((y-w.im) / (-w.re)) - (-w).arg

private theorem factorArg_deriv {w : ℂ} (hw : w.re < 0) (y : ℝ) :
    HasDerivAt (factorArg w) ((I*y-w)⁻¹).re y := by
  have hh := ((Real.hasDerivAt_arctan ((y-w.im)/(-w.re))).comp y
    (((hasDerivAt_id' y).sub_const w.im).div_const (-w.re))).sub_const (-w).arg
  have hne : (-w.re)*(-w.re)+(y-w.im)*(y-w.im) ≠ 0 := by nlinarith
  convert hh using 1
  · rfl
  simp only [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.I_mul_re, Complex.I_mul_im, ofReal_im, ofReal_re, neg_zero, zero_sub]
  have hw' : 0 < -w.re := by linarith
  field_simp [hw.ne]

private theorem factorArg_polar {w : ℂ} (hw : w.re < 0) (y : ℝ) :
    (I*y-w)/(-w) = (‖(I*y-w)/(-w)‖ : ℂ) * wave (factorArg w y) := by
  have hp : 0 < (I*y-w).re := by simpa using hw
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
  have he := Real.arctan_tan ha.1 ha.2
  rw [Complex.tan_arg] at he
  simp only [sub_re, sub_im, I_mul_re, I_mul_im, ofReal_re, ofReal_im, neg_zero, zero_sub] at he
  rw [factorArg, he, wave, ofReal_sub, mul_sub, Complex.exp_sub, norm_div, ofReal_div,
    div_mul_div_comm, mul_comm I ((I*y-w).arg : ℂ), Complex.norm_mul_exp_arg_mul_I,
    mul_comm I ((-w).arg : ℂ), Complex.norm_mul_exp_arg_mul_I]

/-- Globally defined real phase, normalized by the factors at zero. -/
noncomputable def spectralArgument (n : ℕ) (y : ℝ) :=
  ∑ j : Fin n, factorArg (stableRoot n j.val) y

theorem spectralArgument_polar (n : ℕ) (y : ℝ) :
    complexDenom n (I*y) = (‖complexDenom n (I*y)‖ : ℂ) * wave (spectralArgument n y) := by
  rw [complexDenom_factor, norm_prod, Complex.ofReal_prod, spectralArgument, wave,
    Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => factorArg_polar (stableRoot_re_neg j.isLt) y

theorem spectralArgument_hasDerivAt (n : ℕ) (y : ℝ) :
    HasDerivAt (spectralArgument n)
      (∑ j : Fin n, ((I*y-stableRoot n j.val)⁻¹).re) y := by
  exact HasDerivAt.fun_sum (A := fun j : Fin n => factorArg (stableRoot n j.val))
    (A' := fun j => ((I*y-stableRoot n j.val)⁻¹).re)
    fun j _ => factorArg_deriv (stableRoot_re_neg j.isLt) y

#print axioms spectralArgument_polar
#print axioms spectralArgument_hasDerivAt

end KiwiLean.R411
