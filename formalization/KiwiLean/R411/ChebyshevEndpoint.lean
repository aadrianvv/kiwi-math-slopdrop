import KiwiLean.R411.SplineWitness
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Identification of the normalization used in the endpoint tests with the
actual Chebyshev jet. The recurrence follows from the Chebyshev ODE. -/
noncomputable section
namespace KiwiLean.R411.Spline
open Polynomial Polynomial.Chebyshev

theorem D_step {n k : ℕ} (hk : k < n) :
    (2 * (k:ℝ) + 1) * D n (k+1) = ((n:ℝ)^2 - (k:ℝ)^2) * D n k := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : ((n-k).factorial : ℝ) = ((n:ℝ)-k) * (n-(k+1)).factorial := by
    conv => lhs; rw [show n-k = n-(k+1)+1 by omega, Nat.factorial_succ]
    rw [Nat.cast_mul, show n-(k+1)+1=n-k by omega, Nat.cast_sub hk.le]
  have hdiff : 0 < (n:ℝ) - k := sub_pos.mpr (by exact_mod_cast hk)
  unfold D
  rw [← Nat.add_assoc n k 1, Nat.factorial_succ (n+k), he,
    show 2*(k+1)=2*k+1+1 by omega, Nat.factorial_succ (2*k+1), Nat.factorial_succ (2*k),
    Nat.factorial_succ k, pow_succ]
  push_cast
  field_simp
  ring

theorem D_eval {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (derivative^[k] (T ℝ n)).eval 1 = D n k := by
  induction k with
  | zero =>
    have hn' : (n:ℝ) ≠ 0 := by positivity
    simp [T_eval_one, D, hn', Nat.factorial_ne_zero]
  | succ k ih =>
    have h := iterate_derivative_T_eval_one_recurrence (R := ℝ) n k
    push_cast at h
    apply mul_left_cancel₀ (show (2*(k:ℝ)+1) ≠ 0 by positivity)
    rw [h, ih (by omega), D_step (by omega : k < n)]

theorem eval_iterated_deriv (p : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun x => p.eval x) = fun x => (derivative^[k] p).eval x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun _ => Polynomial.deriv _

theorem chebyshev_endpoint {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    iteratedDeriv k (fun x => (T ℝ n).eval x) 1 = D n k := by
  rw [eval_iterated_deriv]
  exact D_eval hn hk

#print axioms chebyshev_endpoint
end KiwiLean.R411.Spline
