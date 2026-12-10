module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import KiwiLean.AuditC3Core
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The medium-degree tangent certificate and the integral bounds used in its replay. -/

@[expose] public section
namespace KiwiLean.AuditC3

open Finset Set MeasureTheory
open scoped Polynomial

/-- The exact beta factor integrating an ordinary monomial with its damping power. -/
def mediumBeta (D n : ℕ) : ℚ := (D.factorial : ℚ) * (n.factorial : ℚ) / ((D+n+1).factorial : ℚ)

/-- Ordinary weighted moment of a kernel on the unit interval. -/
noncomputable def powerMoment (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in Ioo (0:ℝ) 1, w x * x^n

/-- Logarithmic weighted moment of a kernel on the unit interval. -/
noncomputable def logMoment (w : ℝ → ℝ) (e : ℕ) : ℝ :=
  ∫ x in Ioo (0:ℝ) 1, w x * (-Real.log (1-x^e))

/-- Product kernel at a medium-degree profile, allowing real multiplicities. -/
noncomputable def mediumKernel (U : ℝ → ℝ) (E : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  U x * ∏ e ∈ E, (1-x^e)^(c e)

private theorem one_sub_pow_pos {e : ℕ} (he : 0 < e) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < 1-x^e :=
  sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 he.ne')

private theorem kernel_tangent_pointwise (U : ℝ → ℝ) (E : Finset ℕ) (c c₀ : ℕ → ℝ)
    (hE : ∀ e ∈ E, 0 < e) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hU : 0 ≤ U x) :
    mediumKernel U E c₀ x -
      ∑ e ∈ E, (c e-c₀ e)*(mediumKernel U E c₀ x * (-Real.log (1-x^e))) ≤
      mediumKernel U E c x := by
  let w := mediumKernel U E c₀ x
  let Z := ∑ e ∈ E, Real.log (1-x^e)*(c e-c₀ e)
  have hpos (e : ℕ) (he : e ∈ E) := one_sub_pow_pos (hE e he) hx
  have hw : 0 ≤ w := mul_nonneg hU (prod_nonneg fun e he => Real.rpow_nonneg (hpos e he).le _)
  have hfactor : mediumKernel U E c x = w*Real.exp Z := by
    unfold Z w mediumKernel
    rw [Real.exp_sum, mul_assoc, ← prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro e he
    rw [← Real.rpow_def_of_pos (hpos e he), ← Real.rpow_add (hpos e he)]
    congr 1
    ring
  have hlin : w - (∑ e ∈ E, (c e-c₀ e)*(w*(-Real.log (1-x^e)))) = w*(Z+1) := by
    unfold Z
    rw [mul_add, mul_sum]
    have he : (∑ e ∈ E, (c e-c₀ e)*(w*(-Real.log (1-x^e)))) =
        -(∑ e ∈ E, w*(Real.log (1-x^e)*(c e-c₀ e))) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro e _
      ring
    rw [he]
    ring
  rw [hfactor]
  change w - _ ≤ _
  rw [hlin]
  exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp Z) hw

/-- The integrated supporting inequality, valid for every real profile and
any reference profile whose kernel and logarithmic moments are integrable. -/
theorem medium_tangent (U : ℝ → ℝ) (E : Finset ℕ) (c c₀ : ℕ → ℝ)
    (hE : ∀ e ∈ E, 0 < e) (hU : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ U x)
    (hK : IntegrableOn (mediumKernel U E c) (Ioo (0:ℝ) 1))
    (hK₀ : IntegrableOn (mediumKernel U E c₀) (Ioo (0:ℝ) 1))
    (hL : ∀ e ∈ E, IntegrableOn
      (fun x => mediumKernel U E c₀ x * (-Real.log (1-x^e))) (Ioo (0:ℝ) 1)) :
    powerMoment (mediumKernel U E c₀) 0 -
      ∑ e ∈ E, (c e-c₀ e)*logMoment (mediumKernel U E c₀) e ≤
      powerMoment (mediumKernel U E c) 0 := by
  have hs (e : ℕ) (he : e ∈ E) :
      IntegrableOn (fun x => (c e-c₀ e)*(mediumKernel U E c₀ x * (-Real.log (1-x^e))))
        (Ioo (0:ℝ) 1) := (hL e he).const_mul _
  have hsum : IntegrableOn
      (fun x => ∑ e ∈ E, (c e-c₀ e)*(mediumKernel U E c₀ x * (-Real.log (1-x^e))))
      (Ioo (0:ℝ) 1) := integrable_finsetSum _ hs
  have hineq := setIntegral_mono_on (hK₀.sub hsum) hK measurableSet_Ioo
    (fun x hx => kernel_tangent_pointwise U E c c₀ hE hx (hU x hx))
  simp only [Pi.sub_apply] at hineq
  rw [integral_sub hK₀ hsum, integral_finsetSum E hs] at hineq
  simpa only [powerMoment, pow_zero, mul_one, logMoment, integral_const_mul] using hineq

/-- The beta integral with natural exponents, in the rational normalization
used by the coefficient replay. -/
theorem powerMoment_beta (D n : ℕ) :
    powerMoment (fun x => (1-x)^D) n = (mediumBeta D n : ℝ) := by
  have hc : Complex.betaIntegral ((n:ℂ)+1) ((D:ℂ)+1) =
      (powerMoment (fun x => (1-x)^D) n : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      powerMoment, ← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x _
    simp only [add_sub_cancel_right, Complex.cpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_sub, Complex.ofReal_one, mul_comm]
  have hn : 0 < (((n:ℂ)+1).re) := by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
  have hD : 0 < (((D:ℂ)+1).re) := by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
  have hgamma := Complex.betaIntegral_eq_Gamma_mul_div _ _ hn hD
  rw [Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    show (n:ℂ)+1+((D:ℂ)+1) = ((D+n+1:ℕ):ℂ)+1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial] at hgamma
  rw [hc] at hgamma
  apply Complex.ofReal_injective
  rw [hgamma]
  simp [mediumBeta]
  ring

/-- The finite expansion of a weighted beta moment against a polynomial. -/
theorem powerMoment_poly (s : Finset ℕ) (coeff : ℕ → ℕ) (D n : ℕ) :
    powerMoment (fun x => (1-x)^D * ∑ k ∈ s, (coeff k:ℝ)*x^k) n =
      ∑ k ∈ s, (coeff k:ℝ)*(mediumBeta D (n+k):ℝ) := by
  have he (x : ℝ) : (1-x)^D * (∑ k ∈ s, (coeff k:ℝ)*x^k) * x^n =
      ∑ k ∈ s, (coeff k:ℝ)*((1-x)^D*x^(n+k)) := by
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro k _
    rw [pow_add]
    ring
  have hi (k : ℕ) : IntegrableOn (fun x : ℝ => (coeff k:ℝ)*((1-x)^D*x^(n+k)))
      (Ioo (0:ℝ) 1) := by
    have hc : Continuous (fun x : ℝ => (coeff k:ℝ)*((1-x)^D*x^(n+k))) := by fun_prop
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  simp only [powerMoment, he]
  rw [integral_finsetSum _ (fun k _ => hi k)]
  apply sum_congr rfl
  intro k _
  rw [integral_const_mul]
  exact congrArg ((coeff k:ℝ)*·) (powerMoment_beta D (n+k))

/-- Pointwise bounds on the damped kernel used in the log-tail estimate. -/
structure DampedWeight (D : ℕ) (C : ℝ) (w : ℝ → ℝ) : Prop where
  measurable : Measurable w
  const_nonneg : 0 ≤ C
  nonneg : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ w x
  upper : ∀ x ∈ Ioo (0:ℝ) 1, w x ≤ C*(1-x)^D

theorem dampedWeight_poly (s : Finset ℕ) (coeff : ℕ → ℕ) (D : ℕ) :
    DampedWeight D (∑ k ∈ s, (coeff k:ℝ))
      (fun x => (1-x)^D * ∑ k ∈ s, (coeff k:ℝ)*x^k) := by
  have hc : Continuous (fun x : ℝ => (1-x)^D * ∑ k ∈ s, (coeff k:ℝ)*x^k) := by fun_prop
  refine ⟨hc.measurable, by positivity, ?_, ?_⟩
  · intro x hx
    have hx0 := hx.1.le
    have hx1 : 0 ≤ 1-x := sub_nonneg.mpr hx.2.le
    positivity
  · intro x hx
    have hx1 : 0 ≤ 1-x := sub_nonneg.mpr hx.2.le
    rw [mul_comm (∑ k ∈ s, (coeff k:ℝ)) ((1-x)^D)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx1 _)
    apply sum_le_sum
    intro k _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1.le hx.2.le)
      (Nat.cast_nonneg (coeff k))

theorem DampedWeight.power_integrable {D : ℕ} {C : ℝ} {w : ℝ → ℝ}
    (hw : DampedWeight D C w) (n : ℕ) :
    IntegrableOn (fun x => w x*x^n) (Ioo (0:ℝ) 1) := by
  have hm := hw.measurable
  have hf : Measurable (fun x => w x*x^n) := by fun_prop
  refine IntegrableOn.of_bound measure_Ioo_lt_top hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
  have hp : 0 ≤ x^n := pow_nonneg hx.1.le _
  have hq : 0 ≤ 1-x := sub_nonneg.mpr hx.2.le
  have hq' : 1-x ≤ 1 := sub_le_self _ hx.1.le
  rw [Real.norm_of_nonneg (mul_nonneg (hw.nonneg _ hx) hp)]
  calc
    _ ≤ w x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1.le hx.2.le) (hw.nonneg _ hx)
    _ ≤ C := by
      rw [mul_one]
      exact (hw.upper _ hx).trans (mul_le_of_le_one_right hw.const_nonneg (pow_le_one₀ hq hq'))

theorem DampedWeight.log_integrable {D e : ℕ} {C : ℝ} {w : ℝ → ℝ}
    (hw : DampedWeight D C w) (hD : 0 < D) (he : 0 < e) :
    IntegrableOn (fun x => w x * (-Real.log (1-x^e))) (Ioo (0:ℝ) 1) := by
  have hm := hw.measurable
  have hf : Measurable (fun x => w x * (-Real.log (1-x^e))) := by fun_prop
  refine IntegrableOn.of_bound measure_Ioo_lt_top hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
  have hb := one_sub_pow_pos he hx
  have hxb : x^e ≤ x := by
    simpa only [pow_one] using pow_le_pow_of_le_one hx.1.le hx.2.le (show 1 ≤ e by omega)
  have hD' : (1-x)^D ≤ 1-x := by
    simpa only [pow_one] using pow_le_pow_of_le_one
      (sub_nonneg.mpr hx.2.le) (sub_le_self 1 hx.1.le) (show 1 ≤ D by omega)
  have hl : 0 ≤ -Real.log (1-x^e) :=
    neg_nonneg.mpr (Real.log_nonpos hb.le (sub_le_self _ (pow_nonneg hx.1.le _)))
  have hlog : -Real.log (1-x^e) ≤ (1-x^e)⁻¹ := by
    linarith only [Real.neg_inv_le_log hb.le]
  rw [Real.norm_of_nonneg (mul_nonneg (hw.nonneg _ hx) hl)]
  calc
    _ ≤ w x * (1-x^e)⁻¹ := mul_le_mul_of_nonneg_left hlog (hw.nonneg _ hx)
    _ ≤ (C*(1-x^e)) * (1-x^e)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hb.le)
      exact (hw.upper _ hx).trans (mul_le_mul_of_nonneg_left (hD'.trans
        (sub_le_sub_left hxb _)) hw.const_nonneg)
    _ = C := by rw [mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]

private theorem factorial_lower (n D : ℕ) :
    n.factorial*n^(D+1) ≤ (D+n+1).factorial := by
  induction D with
  | zero =>
    rw [Nat.zero_add, pow_one, Nat.factorial_succ, Nat.mul_comm]
    simpa only [Nat.zero_add] using Nat.mul_le_mul_right n.factorial (Nat.le_succ n)
  | succ D ih =>
    rw [show D+1+n+1 = (D+n+1)+1 by omega, Nat.factorial_succ,
      show D+1+1 = (D+1)+1 by rfl, pow_succ, ← Nat.mul_assoc]
    rw [Nat.mul_comm (D+n+1+1)]
    exact Nat.mul_le_mul ih (by omega)

theorem mediumBeta_le (D n : ℕ) (hn : 0 < n) :
    (mediumBeta D n : ℝ) ≤ (D.factorial:ℝ)/(n:ℝ)^(D+1) := by
  have hh : (n.factorial:ℝ)*(n:ℝ)^(D+1) ≤ ((D+n+1).factorial:ℝ) := by
    exact_mod_cast factorial_lower n D
  have hpos : 0 < ((D+n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (D+n+1)
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  rw [mediumBeta, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast]
  apply (div_le_div_iff₀ hpos (pow_pos hnp _)).mpr
  calc
    _ = (D.factorial:ℝ)*((n.factorial:ℝ)*(n:ℝ)^(D+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

theorem DampedWeight.powerMoment_nonneg {D n : ℕ} {C : ℝ} {w : ℝ → ℝ}
    (hw : DampedWeight D C w) : 0 ≤ powerMoment w n := by
  apply setIntegral_nonneg measurableSet_Ioo
  exact fun x hx => mul_nonneg (hw.nonneg x hx) (pow_nonneg hx.1.le _)

theorem DampedWeight.powerMoment_le {D n : ℕ} {C : ℝ} {w : ℝ → ℝ}
    (hw : DampedWeight D C w) (hn : 0 < n) :
    powerMoment w n ≤ C*(D.factorial:ℝ)/(n:ℝ)^(D+1) := by
  have hP : Continuous (fun x : ℝ => C*((1-x)^D*x^n)) := by fun_prop
  calc
    powerMoment w n ≤ ∫ x in Ioo (0:ℝ) 1, C*((1-x)^D*x^n) := by
      apply setIntegral_mono_on (hw.power_integrable n) (hP.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        measurableSet_Ioo
      intro x hx
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw.upper _ hx) (pow_nonneg hx.1.le _)
    _ = C*(mediumBeta D n:ℝ) := by rw [integral_const_mul]; exact congrArg (C*·) (powerMoment_beta D n)
    _ ≤ C*((D.factorial:ℝ)/(n:ℝ)^(D+1)) := mul_le_mul_of_nonneg_left (mediumBeta_le D n hn) hw.const_nonneg
    _ = _ := by ring

/-- Index zero denotes the first nonzero term of the logarithm series. -/
noncomputable def logMomentTerm (w : ℝ → ℝ) (e k : ℕ) : ℝ :=
  powerMoment w (e*(k+1))/((k:ℝ)+1)

theorem DampedWeight.logMomentTerm_nonneg {D e k : ℕ} {C : ℝ} {w : ℝ → ℝ}
    (hw : DampedWeight D C w) : 0 ≤ logMomentTerm w e k :=
  div_nonneg hw.powerMoment_nonneg (by positivity)

private theorem logMomentTerm_le {D e k : ℕ} {C : ℝ} {w : ℝ → ℝ}
    (hw : DampedWeight D C w) (he : 0 < e) :
    logMomentTerm w e k ≤
      (C*(D.factorial:ℝ)/(e:ℝ)^(D+1))*((k:ℝ)+1)^(-(D:ℝ)-2) := by
  have hk : 0 < (k:ℝ)+1 := by positivity
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  unfold logMomentTerm
  refine (div_le_div_of_nonneg_right (hw.powerMoment_le (Nat.mul_pos he (by omega))) hk.le).trans_eq ?_
  rw [show -(D:ℝ)-2 = -((D+2:ℕ):ℝ) by push_cast; ring, Real.rpow_neg hk.le, Real.rpow_natCast]
  push_cast
  rw [mul_pow, show D+2 = (D+1)+1 by rfl, pow_succ]
  field_simp
  rw [pow_succ]
  ring

private theorem summable_shifted_rpow (D N : ℕ) :
    Summable (fun k : ℕ => ((k:ℝ)+(N:ℝ)+1)^(-(D:ℝ)-2)) := by
  have hd : 0 ≤ (D:ℝ) := Nat.cast_nonneg _
  have h := (summable_nat_add_iff (N+1) (f:=fun k : ℕ => (k:ℝ)^(-(D:ℝ)-2))).mpr
    (Real.summable_nat_rpow.mpr (by linarith : -(D:ℝ)-2 < -1))
  simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using h

/-- The logarithmic moment is the sum of exact beta moments with their
series denominators. The interchange is justified by a summable p-series bound. -/
theorem DampedWeight.hasSum_logMoment {D e : ℕ} {C : ℝ} {w : ℝ → ℝ}
    (hw : DampedWeight D C w) (he : 0 < e) :
    HasSum (logMomentTerm w e) (logMoment w e) := by
  let F := fun k : ℕ => fun x : ℝ => w x*((x^e)^(k+1)/((k:ℝ)+1))
  have hF (k : ℕ) (x : ℝ) : F k x = (w x*x^(e*(k+1)))/((k:ℝ)+1) := by
    simp only [F, pow_mul, mul_div_assoc]
  have hfEq (k : ℕ) : F k = fun x => (w x*x^(e*(k+1)))/((k:ℝ)+1) := funext (hF k)
  have hI (k : ℕ) : Integrable (F k) (volume.restrict (Ioo (0:ℝ) 1)) := by
    rw [hfEq]
    exact (hw.power_integrable (e*(k+1))).div_const _
  have ht (k : ℕ) : (∫ x in Ioo (0:ℝ) 1, F k x) = logMomentTerm w e k := by
    simp only [hfEq, integral_div, logMomentTerm, powerMoment]
  have hS : Summable (logMomentTerm w e) := by
    refine ((summable_shifted_rpow D 0).mul_left (C*(D.factorial:ℝ)/(e:ℝ)^(D+1))).of_nonneg_of_le
      (fun _ => hw.logMomentTerm_nonneg) ?_
    intro k
    simpa only [Nat.cast_zero,add_zero] using logMomentTerm_le (k:=k) hw he
  have hnorm (k : ℕ) : (∫ x in Ioo (0:ℝ) 1, ‖F k x‖) = logMomentTerm w e k := by
    rw [← ht]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    change ‖F k x‖ = F k x
    rw [hF, Real.norm_of_nonneg]
    exact div_nonneg (mul_nonneg (hw.nonneg _ hx) (pow_nonneg hx.1.le _)) (by positivity)
  have hlog : (∫ x in Ioo (0:ℝ) 1, ∑' k, F k x) = logMoment w e := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have hp : |x^e| < 1 := by
      rw [abs_of_nonneg (pow_nonneg hx.1.le _)]
      exact pow_lt_one₀ hx.1.le hx.2 he.ne'
    exact ((Real.hasSum_pow_div_log_of_abs_lt_one hp).mul_left (w x)).tsum_eq
  have h := hasSum_integral_of_summable_integral_norm hI
    (show Summable fun k => ∫ x in Ioo (0:ℝ) 1, ‖F k x‖ from by simpa only [hnorm] using hS)
  simpa only [ht,hlog] using h

private theorem power_tail_le (D N : ℕ) (hN : 0 < N) :
    (∑' k : ℕ, ((k:ℝ)+(N:ℝ)+1)^(-(D:ℝ)-2)) ≤
      1/(((D:ℝ)+1)*(N:ℝ)^(D+1)) := by
  let f := fun x : ℝ => x^(-(D:ℝ)-2)
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hD : 0 ≤ (D:ℝ) := Nat.cast_nonneg _
  have hp : -(D:ℝ)-2 < -1 := by linarith
  have ha : AntitoneOn f (Ici (N:ℝ)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (hN'.trans_le ha) hab (by linarith)
  have hint : IntegrableOn f (Ioi (N:ℝ)) := integrableOn_Ioi_rpow_of_lt hp hN'
  have h := ha.tsum_comp_add_le_integral N hint (fun x hx =>
    Real.rpow_nonneg ((mem_Ioi.mp hx).trans' hN').le _)
  simp only [f, Nat.cast_add, Nat.cast_one] at h
  rw [integral_Ioi_rpow_of_lt hp hN',
    show -(D:ℝ)-2+1 = -((D:ℝ)+1) by ring,
    show (D:ℝ)+1 = ((D+1:ℕ):ℝ) by simp,
    Real.rpow_neg hN'.le, Real.rpow_natCast] at h
  simpa only [Nat.cast_add, Nat.cast_one, neg_div_neg_eq, div_eq_mul_inv, mul_inv, inv_neg,
    neg_mul_neg, one_mul, mul_comm] using h

/-- The remainder beyond the first `N` logarithm terms is bounded by the
source's exact integral-test constant. -/
theorem DampedWeight.logMoment_truncation {D e N : ℕ} {C : ℝ} {w : ℝ → ℝ}
    (hw : DampedWeight D C w) (he : 0 < e) (hN : 0 < N) :
    let L := ∑ k ∈ range N, logMomentTerm w e k
    L ≤ logMoment w e ∧
      logMoment w e ≤ L + C*(D.factorial:ℝ)/(((D:ℝ)+1)*((e:ℝ)*(N:ℝ))^(D+1)) := by
  let A := C*(D.factorial:ℝ)/(e:ℝ)^(D+1)
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hw.const_nonneg (Nat.cast_nonneg _))
    (pow_nonneg (Nat.cast_nonneg _) _)
  have hs := hw.hasSum_logMoment he
  have htail := (summable_nat_add_iff N).mpr hs.summable
  have hcmp (k : ℕ) : logMomentTerm w e (k+N) ≤ A*((k:ℝ)+(N:ℝ)+1)^(-(D:ℝ)-2) := by
    simpa only [A, Nat.cast_add] using logMomentTerm_le (k:=k+N) hw he
  have hle := htail.tsum_le_tsum hcmp ((summable_shifted_rpow D N).mul_left A)
  rw [tsum_mul_left] at hle
  have hh := hle.trans (mul_le_mul_of_nonneg_left (power_tail_le D N hN) hA)
  have hsum := hs.summable.sum_add_tsum_nat_add N
  rw [hs.tsum_eq] at hsum
  dsimp only
  constructor
  · rw [← hsum]
    exact le_add_of_nonneg_right (tsum_nonneg fun _ => hw.logMomentTerm_nonneg)
  · rw [← hsum]
    apply add_le_add_right
    refine hh.trans_eq ?_
    simp only [A, mul_pow, div_eq_mul_inv, one_mul, mul_inv]
    ring

/-- Total degrees used in the medium-degree rows, including the upper-degree
envelope at forty. -/
def mediumDegrees : Finset ℕ := Icc 2 40

/-- The prefactor of the product for the two leaf-count cases. -/
noncomputable def mediumU (d l : ℕ) (x : ℝ) : ℝ :=
  if l=0 then 1-x^d else (1-x)^l

noncomputable def mediumProfileKernel (d l : ℕ) (es : List ℕ) : ℝ → ℝ :=
  mediumKernel (mediumU d l) mediumDegrees (fun e => (es.count e:ℝ))

def mediumDamping (l : ℕ) (es : List ℕ) : ℕ := es.length + if l=0 then 1 else l

noncomputable def geometricPolynomial (e : ℕ) : ℕ[X] := ∑ k ∈ range e, Polynomial.X^k

/-- The integer polynomial multiplied by the beta factors in the verifier. -/
noncomputable def mediumReferencePoly (d l : ℕ) (es : List ℕ) : ℕ[X] :=
  (if l=0 then geometricPolynomial d else 1)*(es.map geometricPolynomial).prod

private theorem mediumProfileKernel_eq {d l : ℕ} {es : List ℕ}
    (hes : es.toFinset ⊆ mediumDegrees) (x : ℝ) :
    mediumProfileKernel d l es x = mediumU d l x * failProduct es x := by
  simp only [mediumProfileKernel, mediumKernel, Real.rpow_natCast, failProduct,
    prod_list_map_count]
  rw [prod_subset hes]
  intro e _ he
  rw [List.count_eq_zero_of_not_mem (fun h => he (List.mem_toFinset.mpr h)), pow_zero]

private theorem eval_geometricPolynomial (e : ℕ) (x : ℝ) :
    (geometricPolynomial e).eval₂ (Nat.castRingHom ℝ) x = ∑ k ∈ range e, x^k := by
  simp only [geometricPolynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow, Polynomial.eval₂_X]

private theorem failProduct_geometric (es : List ℕ) (x : ℝ) :
    failProduct es x = (1-x)^es.length * (es.map geometricPolynomial).prod.eval₂ (Nat.castRingHom ℝ) x := by
  induction es with
  | nil => simp [failProduct]
  | cons e es ih =>
    change (1-x^e)*failProduct es x =
      (1-x)^(es.length+1) * (geometricPolynomial e*(es.map geometricPolynomial).prod).eval₂ (Nat.castRingHom ℝ) x
    rw [ih, pow_succ, Polynomial.eval₂_mul, eval_geometricPolynomial, ← geom_sum_mul_neg x e]
    ring

theorem mediumProfileKernel_eq_referencePoly {d l : ℕ} {es : List ℕ}
    (hes : es.toFinset ⊆ mediumDegrees) :
    mediumProfileKernel d l es =
      fun x => (1-x)^mediumDamping l es *
        (mediumReferencePoly d l es).eval₂ (Nat.castRingHom ℝ) x := by
  funext x
  rw [mediumProfileKernel_eq hes x, failProduct_geometric, mediumU, mediumDamping,
    mediumReferencePoly, Polynomial.eval₂_mul]
  split_ifs
  · rw [eval_geometricPolynomial, ← geom_sum_mul_neg x d, pow_succ]
    ring
  · rw [Polynomial.eval₂_one, pow_add]
    ring

private theorem eval₂_eq_coeff_sum (P : ℕ[X]) (x : ℝ) :
    P.eval₂ (Nat.castRingHom ℝ) x = ∑ k ∈ range (P.natDegree+1), (P.coeff k:ℝ)*x^k := by
  rw [Polynomial.eval₂_eq_sum]
  change (∑ k ∈ P.support, (P.coeff k:ℝ)*x^k) = _
  have hsub : P.support ⊆ range (P.natDegree+1) := by
    intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero
      (Polynomial.mem_support_iff.mp hk)))
  apply sum_subset hsub
  intro k _ hk
  simp [Polynomial.notMem_support_iff.mp hk]

theorem mediumProfileKernel_damped {d l : ℕ} {es : List ℕ} (hes : es.toFinset ⊆ mediumDegrees) :
    let P := mediumReferencePoly d l es
    DampedWeight (mediumDamping l es) (∑ k ∈ range (P.natDegree+1), (P.coeff k:ℝ))
      (mediumProfileKernel d l es) := by
  rw [mediumProfileKernel_eq_referencePoly hes]
  simp_rw [eval₂_eq_coeff_sum]
  apply dampedWeight_poly

theorem mediumProfileKernel_moment {d l : ℕ} {es : List ℕ} (hes : es.toFinset ⊆ mediumDegrees) (n : ℕ) :
    let P := mediumReferencePoly d l es
    powerMoment (mediumProfileKernel d l es) n =
      ∑ k ∈ range (P.natDegree+1), (P.coeff k:ℝ)*(mediumBeta (mediumDamping l es) (n+k):ℝ) := by
  rw [mediumProfileKernel_eq_referencePoly hes]
  simp_rw [eval₂_eq_coeff_sum]
  apply powerMoment_poly

private theorem failProduct_nonneg_on (es : List ℕ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    0 ≤ failProduct es x := by
  unfold failProduct
  apply List.prod_nonneg
  intro y hy
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hy
  exact sub_nonneg.mpr (pow_le_one₀ hx.1.le hx.2.le)

private theorem failProduct_map_le_on (es : List ℕ) (f : ℕ → ℕ) (hf : ∀ e, f e ≤ e)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    failProduct (es.map f) x ≤ failProduct es x := by
  induction es with
  | nil => simp [failProduct]
  | cons e es ih =>
    change (1-x^(f e))*failProduct (es.map f) x ≤ (1-x^e)*failProduct es x
    exact mul_le_mul
      (sub_le_sub_left (pow_le_pow_of_le_one hx.1.le hx.2.le (hf e)) _)
      ih (failProduct_nonneg_on _ hx) (sub_nonneg.mpr (pow_le_one₀ hx.1.le hx.2.le))

private theorem continuous_failProduct (es : List ℕ) : Continuous (failProduct es) := by
  induction es with
  | nil => exact continuous_const
  | cons e es ih =>
    change Continuous (fun x : ℝ => (1-x^e)*failProduct es x)
    fun_prop

private theorem groupValue_le_productEnvelope (d l : ℕ) (es : List ℕ) :
    groupValue d l es ≤ (l:ℝ)/2+1-powerMoment (fun x => mediumU d l x*failProduct es x) 0 := by
  simp only [groupValue, powerMoment, pow_zero, mul_one, mediumU,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  split_ifs with hl
  · subst l
    simp only [pow_zero, one_mul]
    have hI (ls : List ℕ) : IntegrableOn (failProduct ls) (Ioo (0:ℝ) 1) :=
      (continuous_failProduct ls).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hJ (ls : List ℕ) : IntegrableOn (fun x : ℝ => x^d*failProduct ls x) (Ioo (0:ℝ) 1) := by
      have hc := (continuous_id.pow d).mul (continuous_failProduct ls)
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hmono := setIntegral_mono_on (hJ (es.map (·-1))) (hJ es) measurableSet_Ioo
      (fun x hx => mul_le_mul_of_nonneg_left (failProduct_map_le_on es (·-1) (fun _ => Nat.sub_le _ _) hx)
        (pow_nonneg hx.1.le _))
    rw [show (fun x : ℝ => (1-x^d)*failProduct es x) =
      (fun x => failProduct es x - x^d*failProduct es x) by funext x; rw [sub_mul, one_mul],
      integral_sub (hI es) (hJ es)]
    linarith
  · simp

theorem groupValue_le_mediumKernel {d l : ℕ} {es : List ℕ} (hes : es.toFinset ⊆ mediumDegrees) :
    groupValue d l es ≤ (l:ℝ)/2+1-powerMoment (mediumProfileKernel d l es) 0 := by
  rw [show mediumProfileKernel d l es = fun x => mediumU d l x * failProduct es x from
    funext (mediumProfileKernel_eq hes)]
  exact groupValue_le_productEnvelope d l es

private theorem mediumU_nonneg (d l : ℕ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 ≤ mediumU d l x := by
  unfold mediumU
  split_ifs
  · exact sub_nonneg.mpr (pow_le_one₀ hx.1.le hx.2.le)
  · exact pow_nonneg (sub_nonneg.mpr hx.2.le) l

private theorem groupBound_le_mediumTangent (d l : ℕ) (es ref : List ℕ) (g : ℝ)
    (hes : es.toFinset ⊆ mediumDegrees) (href : ref.toFinset ⊆ mediumDegrees)
    (hg : g ≤ (l:ℝ)/2+1-powerMoment (mediumProfileKernel d l es) 0) :
    let w := mediumProfileKernel d l ref
    g ≤ (l:ℝ)/2+1-powerMoment w 0 -
      (∑ e ∈ mediumDegrees, (ref.count e:ℝ)*logMoment w e) +
      ∑ e ∈ mediumDegrees, (es.count e:ℝ)*logMoment w e := by
  have hs : 0 < mediumDamping l ref := by unfold mediumDamping; split_ifs <;> omega
  have hE (e : ℕ) (he : e ∈ mediumDegrees) : 0 < e :=
    (by decide : 0 < 2).trans_le (mem_Icc.mp he).1
  have hI (ls : List ℕ) (hls : ls.toFinset ⊆ mediumDegrees) :
      IntegrableOn (mediumProfileKernel d l ls) (Ioo (0:ℝ) 1) := by
    simpa only [pow_zero,mul_one] using (mediumProfileKernel_damped (d:=d) (l:=l) hls).power_integrable 0
  have hL (e : ℕ) (he : e ∈ mediumDegrees) :
      IntegrableOn (fun x => mediumProfileKernel d l ref x*(-Real.log (1-x^e)))
        (Ioo (0:ℝ) 1) := (mediumProfileKernel_damped href).log_integrable hs (hE e he)
  have ht := medium_tangent (mediumU d l) mediumDegrees
    (fun e => (es.count e:ℝ)) (fun e => (ref.count e:ℝ)) hE
      (fun _ hx => mediumU_nonneg d l hx) (hI es hes) (hI ref href) hL
  change powerMoment (mediumProfileKernel d l ref) 0 -
    (∑ e ∈ mediumDegrees, ((es.count e:ℝ)-(ref.count e:ℝ))*logMoment (mediumProfileKernel d l ref) e) ≤
      powerMoment (mediumProfileKernel d l es) 0 at ht
  simp only [sub_mul, sum_sub_distrib] at ht
  dsimp only
  linarith only [hg, ht]

/-- The exact tangent expression for an actual neighbor list and a reference list. -/
theorem groupValue_le_mediumTangent (d l : ℕ) (es ref : List ℕ)
    (hes : es.toFinset ⊆ mediumDegrees) (href : ref.toFinset ⊆ mediumDegrees) :
    let w := mediumProfileKernel d l ref
    groupValue d l es ≤ (l:ℝ)/2+1-powerMoment w 0 -
      (∑ e ∈ mediumDegrees, (ref.count e:ℝ)*logMoment w e) +
      ∑ e ∈ mediumDegrees, (es.count e:ℝ)*logMoment w e :=
  groupBound_le_mediumTangent d l es ref _ hes href (groupValue_le_mediumKernel hes)

/-- Clamping every neighbor degree at forty increases the common
medium-degree envelope, so the tangent also covers unbounded neighbor degrees. -/
theorem groupValue_le_mediumTangent_clamped (d l : ℕ) (es ref : List ℕ)
    (hes : ∀ e ∈ es, 2 ≤ e) (href : ref.toFinset ⊆ mediumDegrees) :
    let w := mediumProfileKernel d l ref
    groupValue d l es ≤ (l:ℝ)/2+1-powerMoment w 0 -
      (∑ e ∈ mediumDegrees, (ref.count e:ℝ)*logMoment w e) +
      ∑ e ∈ mediumDegrees, ((es.map (fun x => min x 40)).count e:ℝ)*logMoment w e := by
  let f : ℕ → ℕ := fun e => min e 40
  have hsub : (es.map f).toFinset ⊆ mediumDegrees := by
    intro e he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact mem_Icc.mpr ⟨le_min (hes _ hu) (by decide), min_le_right _ _⟩
  have hU : Continuous (mediumU d l) := by unfold mediumU; split_ifs <;> fun_prop
  have hc (ls : List ℕ) :
      IntegrableOn (fun x => mediumU d l x * failProduct ls x) (Ioo (0:ℝ) 1) :=
    (hU.mul (continuous_failProduct ls)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hle : powerMoment (mediumProfileKernel d l (es.map f)) 0 ≤
      powerMoment (fun x => mediumU d l x * failProduct es x) 0 := by
    simp only [powerMoment, mediumProfileKernel_eq hsub, pow_zero, mul_one]
    apply setIntegral_mono_on (hc (es.map f)) (hc es) measurableSet_Ioo
    intro x hx
    exact mul_le_mul_of_nonneg_left (failProduct_map_le_on es f (fun _ => min_le_left _ _) hx)
      (mediumU_nonneg d l hx)
  exact groupBound_le_mediumTangent d l (es.map f) ref _ hsub href
    ((groupValue_le_productEnvelope d l es).trans (sub_le_sub_left hle _))

#print axioms medium_tangent
#print axioms powerMoment_poly
#print axioms DampedWeight.logMoment_truncation
#print axioms groupValue_le_mediumTangent
#print axioms groupValue_le_mediumTangent_clamped

end KiwiLean.AuditC3
