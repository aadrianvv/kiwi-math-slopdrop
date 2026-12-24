import KiwiLean.R007.PinWindowSqueeze
/-! Relative, rather than absolute, boundary price on an arbitrarily rare outside event.
A single unit block surviving at level -1 with probability p is enough, by Gaussian
association plus log-concavity. No uniform conditional density estimate is postulated. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real Set Filter
open scoped Topology

theorem block_log_price {p x y z u v ε : ℝ} (hp : 0 < p) (h1 : p ≤ 1) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hu : 0 ≤ u) (_hv : 0 ≤ v) (hs : u+v=1) (he : u≤ε)
    (association : p*z ≤ x) (mix : x^u*z^v ≤ y) : z ≤ exp (-(log p)*ε)*y := by
  rcases hz.eq_or_lt with h|h
  · rw [←h];exact mul_nonneg (exp_pos _).le hy
  have hx : 0 < x := (mul_pos hp h).trans_le association
  have hy' : 0 < y := (mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos h _)).trans_le mix
  have m := log_le_log (mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos h _)) mix
  rw [log_mul (rpow_pos_of_pos hx _).ne' (rpow_pos_of_pos h _).ne',log_rpow hx,log_rpow h] at m
  have a := log_le_log (mul_pos hp h) association
  rw [log_mul hp.ne' h.ne'] at a
  have w := mul_le_mul_of_nonneg_left a hu
  have uv := congrArg (fun r : ℝ => r*log z) hs
  have esc := mul_le_mul_of_nonneg_left he (neg_nonneg.mpr (log_nonpos hp.le h1))
  have L : log z ≤ -(log p)*ε + log y := by nlinarith only [m,w,uv,esc]
  simpa only [exp_log h, exp_add,exp_log hy'] using exp_le_exp.mpr L

/-- The cost of modifying a finite list of blocks depends only on the sum of
wall displacements, not on the number of blocks or the baseline probability. -/
theorem sum_block_prices (f e : ℕ → ℝ) (c : ℝ) (step : ∀ j, f (j+1) ≤ exp (c*e j)*f j) (n : ℕ) :
    f n ≤ exp (c*∑ j ∈ Finset.range n, e j)* f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply (step n).trans
    apply (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans_eq
    rw [Finset.sum_range_succ,mul_add,exp_add]
    ring

#print axioms block_log_price
#print axioms sum_block_prices
end KiwiLean.R007.Gaussian
