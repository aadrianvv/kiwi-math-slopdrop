import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating the annular logarithmic-derivative bound

FIXED-COUNTS.md §3, (103) to (107). Start where |F|=1 and follow
the shortest signed angle. A local logarithm of F/F(basepoint)
gives the true log-modulus derivative without a global branch.
Grönwall applies to the signed scalar log modulus, including
where the absolute value is not differentiable.
-/

namespace KiwiLean.R400.FixedBoundaryGrowth

open Set Filter Complex
open scoped Topology ComplexConjugate
noncomputable section

private theorem scalar_growth_pos {v v' : ℝ → ℝ} {B K t : ℝ}
    (Bpos : 0 < B) (tpos : 0 ≤ t) (atZero : v 0 = 0)
    (d : ∀ s : ℝ, HasDerivAt v (v' s) s)
    (step : ∀ s : ℝ, |v' s| ≤ B*(K+|v s|)) :
    |v t| ≤ K*(Real.exp (B*t)-1) := by
  have cont : Continuous v := continuous_iff_continuousAt.2 (fun s => (d s).continuousAt)
  have ht : t ∈ Icc (0:ℝ) t := ⟨tpos, le_rfl⟩
  have est := norm_le_gronwallBound_of_norm_deriv_right_le (δ:=0) (K:=B) (ε:=B*K)
    cont.continuousOn (fun s _ => (d s).hasDerivWithinAt)
    (by rw [atZero, norm_zero]) (fun s _ => by
      simp only [Real.norm_eq_abs]
      linarith [step s]) t ht
  have cancel : B*K/B = K := by rw [mul_comm B K, mul_div_cancel_right₀ _ Bpos.ne']
  simpa only [Real.norm_eq_abs, gronwallBound_of_K_ne_0 Bpos.ne', sub_zero,
    zero_mul, zero_add, cancel] using est

theorem scalar_log_growth {v v' : ℝ → ℝ} {B K : ℝ}
    (Bpos : 0 < B) (atZero : v 0 = 0)
    (d : ∀ s : ℝ, HasDerivAt v (v' s) s)
    (step : ∀ s : ℝ, |v' s| ≤ B*(K+|v s|)) (t : ℝ) :
    K+|v t| ≤ K*Real.exp (B*|t|) := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    linarith [scalar_growth_pos Bpos ht atZero d step]
  have negative : t < 0 := lt_of_not_ge ht
  let g : ℝ → ℝ := fun s => v (-s)
  let g' : ℝ → ℝ := fun s => -v' (-s)
  have derivG (s : ℝ) : HasDerivAt g (g' s) s := by
    change HasDerivAt (v ∘ (Neg.neg : ℝ → ℝ)) (-v' (-s)) s
    simpa only [id_eq, mul_neg, mul_one] using
      (d (-s)).comp s (hasDerivAt_id s).neg
  have stepG (s : ℝ) : |g' s| ≤ B*(K+|g s|) := by
    change |-v' (-s)| ≤ B*(K+|v (-s)|)
    rw [abs_neg]
    exact step (-s)
  have startG : g 0 = 0 := by simpa [g] using atZero
  have r := scalar_growth_pos Bpos (by linarith : 0 ≤ -t) startG derivG stepG
  change |v (-(-t))| ≤ K*(Real.exp (B*(-t))-1) at r
  rw [neg_neg] at r
  rw [abs_of_nonpos negative.le]
  linarith

private theorem normLog_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (d : HasDerivAt f f' t) (nonzero : ∀ s, f s ≠ 0) :
    HasDerivAt (fun s => Real.log ‖f s‖) (f'/f t).re t := by
  have g : HasDerivAt (fun s => Complex.log (f s/f t)) (f'/f t) t := by
    have safe : f t/f t ∈ Complex.slitPlane := by rw [div_self (nonzero t)]; exact Complex.one_mem_slitPlane
    simpa only [div_self (nonzero t), div_one] using (d.div_const (f t)).clog_real safe
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t g
  change HasDerivAt (fun s => (Complex.log (f s/f t)).re) (f'/f t).re t at h
  apply (h.add_const (Real.log ‖f t‖)).congr_of_eventuallyEq
  filter_upwards with s
  simp only [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr (nonzero s))
    (norm_ne_zero_iff.mpr (nonzero t)), sub_add_cancel]

private def complexArc (direction u : ℂ) : ℂ :=
  23*direction*Complex.exp (u*Complex.I)

def arc (direction : ℂ) (t : ℝ) : ℂ := complexArc direction (t:ℂ)

theorem arc_norm {direction : ℂ} (unit : ‖direction‖=1) (t : ℝ) :
    ‖arc direction t‖=23 := by
  rw [arc, complexArc, norm_mul, norm_mul, unit, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
  norm_num

theorem arc_zero (direction : ℂ) : arc direction 0 = 23*direction := by
  simp [arc, complexArc]

private theorem complexArc_deriv (direction u : ℂ) :
    HasDerivAt (complexArc direction) (complexArc direction u*Complex.I) u := by
  have d := (((hasDerivAt_id u).mul_const Complex.I).cexp).const_mul (23*direction)
  change HasDerivAt (fun v : ℂ => 23*direction*Complex.exp (v*Complex.I))
    (23*direction*Complex.exp (u*Complex.I)*Complex.I) u
  simpa only [id_eq, one_mul, mul_assoc] using d

-- The principal angle supplies a shortest signed route, including π at the antipode.
theorem arc_arg_eq {direction z : ℂ} (unit : ‖direction‖=1) (circle : ‖z‖=23) :
    arc direction (((conj direction/23)*z).arg) = z := by
  let q := (conj direction/23)*z
  have qnorm : ‖q‖=1 := by
    rw [show q = (conj direction/23)*z by rfl, norm_mul, norm_div, Complex.norm_conj, unit, circle]
    norm_num
  have eq : Complex.exp ((q.arg:ℂ)*Complex.I) = q := by
    simpa only [qnorm, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I q
  have pair : direction * conj direction = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, unit]
    norm_num
  change 23*direction*Complex.exp ((q.arg:ℂ)*Complex.I) = z
  rw [eq]
  calc
    _ = (direction * conj direction)*z := by dsimp only [q]; ring
    _ = _ := by rw [pair, one_mul]

def logDerivative (F : ℂ → ℂ) (z : ℂ) : ℂ := deriv F z / F z

/-- The exact signed derivative of the log modulus on the real arc. -/
theorem log_on_arc_hasDerivAt {F : ℂ → ℂ} {direction : ℂ}
    (unit : ‖direction‖=1)
    (holomorphic : ∀ z, ‖z‖=23 → DifferentiableAt ℂ F z)
    (nonzero : ∀ z, ‖z‖=23 → F z ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => Real.log ‖F (arc direction s)‖)
      ((arc direction t * Complex.I) * logDerivative F (arc direction t)).re t := by
  let u := arc direction t
  have d := ((holomorphic u (arc_norm unit t)).hasDerivAt.comp (t:ℂ)
    (complexArc_deriv direction (t:ℂ))).comp_ofReal
  have dd : HasDerivAt (fun s : ℝ => F (arc direction s)) (deriv F u*(u*Complex.I)) t := d
  apply (normLog_hasDerivAt dd (fun s => nonzero _ (arc_norm unit s))).congr_deriv
  change (deriv F u * (u*Complex.I)/F u).re = ((u*Complex.I) * (deriv F u/F u)).re
  congr 1
  ring

/-- The original consequence of (103) before rounding B and K.
Only the readout needs nonzero F'/F for the unrounded log. -/
theorem log_boundary_of_pointwise {F : ℂ → ℂ} {direction z : ℂ} {B K : ℝ}
    (Bpos : 0 < B) (Kpos : 0 < K)
    (unit : ‖direction‖=1) (circle : ‖z‖=23)
    (base : ‖F (23*direction)‖=1)
    (holomorphic : ∀ w, ‖w‖=23 → DifferentiableAt ℂ F w)
    (nonzero : ∀ w, ‖w‖=23 → F w ≠ 0)
    (pointwise : ∀ w, ‖w‖=23 →
      23*‖logDerivative F w‖ ≤ B*(K+|Real.log ‖F w‖|))
    (readNonzero : logDerivative F z ≠ 0) :
    Real.log (23*‖logDerivative F z‖) ≤ Real.log (B*K) + B*|((conj direction/23)*z).arg| := by
  let v : ℝ → ℝ := fun s => Real.log ‖F (arc direction s)‖
  let v' : ℝ → ℝ := fun s => ((arc direction s*Complex.I)*logDerivative F (arc direction s)).re
  have start : v 0 = 0 := by simp only [v, arc_zero, base, Real.log_one]
  have bound (s : ℝ) : |v' s| ≤ B*(K+|v s|) := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, norm_mul, arc_norm unit, Complex.norm_I, mul_one]
    exact pointwise _ (arc_norm unit s)
  let t := ((conj direction/23)*z).arg
  have same : arc direction t = z := arc_arg_eq unit circle
  have est := scalar_log_growth Bpos start (log_on_arc_hasDerivAt unit holomorphic nonzero) bound t
  change K+|Real.log ‖F (arc direction t)‖| ≤ K*Real.exp (B*|t|) at est
  rw [same] at est
  have grow : 23*‖logDerivative F z‖ ≤ (B*K)*Real.exp (B*|t|) := by
    calc
      _ ≤ B*(K+|Real.log ‖F z‖|) := pointwise z circle
      _ ≤ B*(K*Real.exp (B*|t|)) := mul_le_mul_of_nonneg_left est Bpos.le
      _ = _ := by ring
  have pos : 0 < 23*‖logDerivative F z‖ := by positivity
  have slope := Real.log_le_log pos grow
  rw [Real.log_mul (mul_ne_zero Bpos.ne' Kpos.ne') (Real.exp_ne_zero _), Real.log_exp] at slope
  exact slope

/-- The literal angular inequality (107), from (103) at r=23 and a
genuine unit-modulus point. The geometric inputs remain explicit. -/
theorem boundary107_of_pointwise {F : ℂ → ℂ} {direction : ℂ} {B K : ℝ}
    (Bpos : 0 < B) (Kpos : 0 < K) (Bmax : B ≤ 2) (Kmax : K ≤ 11/2)
    (unit : ‖direction‖=1) (base : ‖F (23*direction)‖=1)
    (holomorphic : ∀ w, ‖w‖=23 → DifferentiableAt ℂ F w)
    (nonzero : ∀ w, ‖w‖=23 → F w ≠ 0)
    (pointwise : ∀ w, ‖w‖=23 →
      23*‖logDerivative F w‖ ≤ B*(K+|Real.log ‖F w‖|))
    (z : ℂ) (circle : ‖z‖=23) :
    Real.log (23*‖logDerivative F z‖) ≤
      Real.log 11 + 2*|((conj direction/23)*z).arg| := by
  by_cases hz : logDerivative F z = 0
  · rw [hz, norm_zero, mul_zero, Real.log_zero]
    positivity
  apply (log_boundary_of_pointwise Bpos Kpos unit circle base holomorphic nonzero pointwise hz).trans
  apply add_le_add
  · apply Real.log_le_log (mul_pos Bpos Kpos)
    calc
      B*K ≤ 2*(11/2) := mul_le_mul Bmax Kmax Kpos.le (by norm_num)
      _ = 11 := by norm_num
  · exact mul_le_mul_of_nonneg_right Bmax (abs_nonneg _)

end
end KiwiLean.R400.FixedBoundaryGrowth
