import KiwiLean.R411.KernelSpectrum

/-! # Fourier transforms on the imaginary axis

Apply integration by parts on the open half-line, retaining the nonzero
boundary term at order `n-1`. No limiting passage from the open right
half-plane is required.
-/

namespace KiwiLean.R411

open Complex MeasureTheory Set Filter
open scoped Topology

noncomputable def halfFourier (f : ℝ → ℝ) (v : ℝ) :=
  ∫ y in Ioi (0 : ℝ), Complex.exp (-I*v*y) * (f y : ℂ)

theorem norm_osc (v y : ℝ) : ‖Complex.exp (-I*v*y)‖ = 1 := by
  simp [Complex.norm_exp]

theorem halfFourier_integrable {f : ℝ → ℝ} (hc : Continuous f)
    (hi : IntegrableOn f (Ioi 0)) (v : ℝ) :
    IntegrableOn (fun y : ℝ => Complex.exp (-I*v*y) * (f y : ℂ)) (Ioi 0) := by
  refine hi.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with y
  rw [norm_mul, norm_osc, one_mul, Complex.norm_real]

namespace FundamentalSolution

variable {n : ℕ} {g : ℕ → ℝ → ℝ} (hg : FundamentalSolution n g)
include hg

theorem fourier_step {j : ℕ} (hj : j < n) (v : ℝ) :
    halfFourier (g (j+1)) v = I*v * halfFourier (g j) v - g j 0 := by
  let u := fun y : ℝ => Complex.exp (-I*v*y)
  let f := fun y : ℝ => (g j y : ℂ)
  have hc : Continuous (u*f) := by
    have := hg.cont j hj.le
    unfold u f
    fun_prop
  have hu (y : ℝ) (_ : y ∈ Ioi (0 : ℝ)) : HasDerivAt u (-I*v*u y) y := by
    simpa [u, mul_comm] using ((hasDerivAt_id' y).ofReal_comp.const_mul (-I*v)).cexp
  have hf (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : HasDerivAt f (g (j+1) y : ℂ) y :=
    (hg.step j hj y hy).ofReal_comp
  have hz : Tendsto (u*f) (𝓝[>] 0) (𝓝 (g j 0 : ℂ)) := by
    simpa [u, f] using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have ht : Tendsto (u*f) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [u, f, Pi.mul_apply, norm_mul, norm_osc, one_mul, Complex.norm_real,
      norm_zero] using! (show Tendsto (fun y => ‖(u*f) y‖) atTop (𝓝 ‖(0 : ℝ)‖) by
        simpa only [u, f, Pi.mul_apply, norm_mul, norm_osc, one_mul, Complex.norm_real]
          using (hg.decay j hj).norm)
  have hi := halfFourier_integrable (hg.cont _ hj) (hg.integrable _ hj) v
  have hi' : IntegrableOn ((fun y => -I*v*u y)*f) (Ioi 0) := by
    simpa only [u, f, Pi.mul_def, mul_assoc] using!
      (halfFourier_integrable (hg.cont j hj.le) (hg.integrable j hj.le) v).const_mul (-I*v)
  have he := integral_Ioi_mul_deriv_eq_deriv_mul hu hf hi hi' hz ht
  simp only [u, f, mul_assoc (-I*v), integral_const_mul, zero_sub] at he
  unfold halfFourier
  rw [he]
  ring

theorem fourier_lower {j : ℕ} (hj : j < n) (v : ℝ) :
    halfFourier (g j) v = (I*v)^j * halfFourier (g 0) v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [hg.fourier_step (by omega) v, hg.trace_zero j hj, ofReal_zero, sub_zero,
      ih (by omega), pow_succ']
    ring

private theorem fourier_top (v : ℝ) :
    halfFourier (g n) v = (I*v)^n * halfFourier (g 0) v - 1 := by
  have hn := hg.pos
  have he := hg.fourier_step (show n-1 < n by omega) v
  rw [hg.fourier_lower (show n-1 < n by omega) v, hg.trace_one, ofReal_one,
    ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn] at he
  exact he

private theorem fourier_ode (v : ℝ) :
    (∑ j ∈ Finset.range (n+1), (coeff n j : ℂ) * halfFourier (g j) v) = 0 := by
  let F := fun j (y : ℝ) => (coeff n j : ℂ) * (Complex.exp (-I*v*y) * g j y)
  have hi : ∀ j ∈ Finset.range (n+1), IntegrableOn (F j) (Ioi 0) := by
    intro j hj
    have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact (halfFourier_integrable (hg.cont _ hj') (hg.integrable _ hj') v).const_mul _
  unfold halfFourier
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum (f := F) _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  simp only [F, mul_left_comm (coeff n _ : ℂ) (Complex.exp _), ← Finset.mul_sum,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, hg.ode y hy, ofReal_zero, mul_zero,
    Pi.zero_apply]

theorem fourier (v : ℝ) : halfFourier (g 0) v = 1 / complexDenom n (I*v) := by
  have he := hg.fourier_ode v
  rw [Finset.sum_range_succ, hg.fourier_top v, coeff_self hg.pos, ofReal_one, one_mul] at he
  have hs : (∑ j ∈ Finset.range n, (coeff n j : ℂ) * halfFourier (g j) v) =
      (∑ j ∈ Finset.range n, (coeff n j : ℂ) * (I*v)^j) * halfFourier (g 0) v := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hg.fourier_lower (Finset.mem_range.mp hj) v, mul_assoc]
  rw [hs] at he
  have hp := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (complexDenom_norm_ge hg.pos v).1)
  apply (eq_div_iff hp).mpr
  rw [complexDenom, Finset.sum_range_succ, coeff_self hg.pos, ofReal_one]
  linear_combination he

theorem fourier_high (v : ℝ) : halfFourier (g n) v = (I*v)^n / complexDenom n (I*v) - 1 := by
  rw [hg.fourier_top v, hg.fourier v, mul_one_div]

#print axioms fourier
#print axioms fourier_high

end FundamentalSolution
end KiwiLean.R411
