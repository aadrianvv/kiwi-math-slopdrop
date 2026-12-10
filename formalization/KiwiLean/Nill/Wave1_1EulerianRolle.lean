import KiwiLean.Nill.Wave1_1EulerianPositive
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv

open Polynomial Filter
open scoped Polynomial Topology
namespace KiwiLean.Wave1_1

noncomputable def eulerianCompactify (d : ℕ) (p : ℝ[X]) (y : ℝ) : ℝ :=
  MvPolynomial.eval ![-y, 1-y] (p.homogenize d) * (1-y)

theorem eulerianCompactify_continuous (d : ℕ) (p : ℝ[X]) :
    Continuous (eulerianCompactify d p) := by
  unfold eulerianCompactify
  exact ((MvPolynomial.continuous_eval (p.homogenize d)).comp (by fun_prop)).mul (by fun_prop)

theorem eulerianCompactify_eval {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    {y : ℝ} (hy : y ≠ 1) :
    eulerianCompactify d p y = p.eval (-y/(1-y)) * (1-y)^(d+1) := by
  have H := eval_homogenize hp ![-y, 1-y] (by simp; exact sub_ne_zero.mpr (Ne.symm hy))
  unfold eulerianCompactify
  rw [H, pow_succ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_assoc]

theorem eulerianCompactify_deriv_zero {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    {y : ℝ} (hy : y < 1) (hz : deriv (eulerianCompactify d p) y = 0) :
    ((d : ℝ)+1) * p.eval (-y/(1-y)) +
      (1 - (-y/(1-y))) * p.derivative.eval (-y/(1-y)) = 0 := by
  have hden : 0 < 1-y := by linarith
  have hi := hasDerivAt_id y
  have ha : HasDerivAt (fun x : ℝ => 1-x) (-1) y := by
    convert (hasDerivAt_const y (1 : ℝ)).sub hi using 1 <;> first | rfl | norm_num
  have hb : HasDerivAt (fun x : ℝ => -x/(1-x)) (-1/(1-y)^2) y := by
    convert hi.neg.div ha hden.ne' using 1
    · rfl
    · change -1 / (1-y)^2 = (-1*(1-y) - (-y)*(-1))/(1-y)^2
      ring
  have hc := HasDerivAt.comp y (p.hasDerivAt (-y/(1-y))) hb
  have hd := hc.mul (ha.pow (d+1))
  have he : (fun x : ℝ => p.eval (-x/(1-x)) * (1-x)^(d+1)) =ᶠ[𝓝 y]
      eulerianCompactify d p := by
    filter_upwards [gt_mem_nhds hy] with x hx
    exact (eulerianCompactify_eval hp hx.ne).symm
  have hd' := (hd.congr_of_eventuallyEq he.symm).deriv
  rw [hz] at hd'
  have hfactor :
      p.derivative.eval (-y/(1-y)) * (-1/(1-y)^2) * (1-y)^(d+1) +
        p.eval (-y/(1-y)) * ((d+1 : ℕ) * (1-y)^(d+1-1) * (-1)) =
      -(1-y)^d * (((d : ℝ)+1) * p.eval (-y/(1-y)) +
        (1 - (-y/(1-y))) * p.derivative.eval (-y/(1-y))) := by
    rw [Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp
    ring
  change 0 = p.derivative.eval (-y/(1-y)) * (-1/(1-y)^2) * (1-y)^(d+1) +
      p.eval (-y/(1-y)) * ((d+1 : ℕ) * (1-y)^(d+1-1) * (-1)) at hd'
  rw [hfactor] at hd'
  exact (mul_eq_zero.mp hd'.symm).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hden.ne'))

#print axioms eulerianCompactify_deriv_zero
end KiwiLean.Wave1_1


