module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact Hempel and annular constants in the fixed-count proof

FIXED-COUNTS.md §3, lines 92–101. Bound the actual Euler Gamma
integral at one quarter, and estimate the complementary angle in
the exact annular factor. These are numerical inequalities for the
literal constants, not a proof of the hyperbolic-density comparison.
-/

namespace KiwiLean.R400.FixedBoundaryConstants

open Set Filter MeasureTheory intervalIntegral
open scoped Interval
noncomputable section

def hempelK : ℝ := Real.Gamma (1/4)^4/(4*Real.pi^2)

def annularB : ℝ :=
  (Real.pi / Real.log 39) / Real.sin (Real.pi * Real.log 23 / Real.log 39)

private theorem exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1-x+x^2/2 := by
  let g : ℝ → ℝ := fun y => 1-y+y^2/2-Real.exp (-y)
  have gd (y : ℝ) : HasDerivAt g (-1+y+Real.exp (-y)) y := by
    have d := (((hasDerivAt_id y).const_sub 1).add ((hasDerivAt_pow 2 y).div_const 2)).sub
      ((hasDerivAt_id y).neg.exp)
    apply d.congr_deriv
    change -1 + (2:ℝ)*y^(2-1)/2 - Real.exp (-y)*(-1) = _
    norm_num
  have mono : Monotone g :=
    monotone_of_deriv_nonneg (fun y => (gd y).differentiableAt)
      (fun y => by rw [(gd y).deriv]; linarith [Real.add_one_le_exp (-y)])
  have h := mono hx
  change 1-0+0^2/2-Real.exp (-(0:ℝ)) ≤ 1-x+x^2/2-Real.exp (-x) at h
  norm_num at h
  linarith

private def gammaIntegrand (t : ℝ) : ℝ := Real.exp (-t)*t^(-(3/4):ℝ)
private def gammaMajorant (t : ℝ) : ℝ := t^(-(3/4):ℝ)-t^(1/4:ℝ)+(1/2:ℝ)*t^(5/4:ℝ)

private theorem gamma_majorant_near {t : ℝ} (ht : 0<t) :
    gammaIntegrand t ≤ gammaMajorant t := by
  have a : t^(1/4:ℝ) = t * t^(-(3/4):ℝ) := by
    rw [show (1/4:ℝ)=1+(-(3/4):ℝ) by norm_num, Real.rpow_add ht, Real.rpow_one]
  have b : t^(5/4:ℝ) = t^2 * t^(-(3/4):ℝ) := by
    rw [show (5/4:ℝ)=2+(-(3/4):ℝ) by norm_num, Real.rpow_add ht, Real.rpow_two]
  unfold gammaIntegrand gammaMajorant
  rw [a,b]
  calc
    _ ≤ (1-t+t^2/2)*t^(-(3/4):ℝ) :=
      mul_le_mul_of_nonneg_right (exp_neg_le_quadratic ht.le) (Real.rpow_nonneg ht.le _)
    _ = _ := by ring

private theorem gamma_majorant_tail {t : ℝ} (ht : 1<t) :
    gammaIntegrand t ≤ Real.exp (-t) := by
  unfold gammaIntegrand
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.rpow_le_one_of_one_le_of_nonpos ht.le (by norm_num))

private theorem integral_gamma_majorant :
    IntervalIntegrable gammaMajorant volume 0 1 ∧
      (∫ t in (0:ℝ)..1, gammaMajorant t) = 4-4/5+2/9 := by
  have a : IntervalIntegrable (fun t : ℝ => t^(-(3/4):ℝ)) volume 0 1 :=
    intervalIntegrable_rpow' (by norm_num)
  have b : IntervalIntegrable (fun t : ℝ => t^(1/4:ℝ)) volume 0 1 :=
    intervalIntegrable_rpow' (by norm_num)
  have c : IntervalIntegrable (fun t : ℝ => t^(5/4:ℝ)) volume 0 1 :=
    intervalIntegrable_rpow' (by norm_num)
  have c' := c.const_mul (1/2:ℝ)
  refine ⟨(a.sub b).add c', ?_⟩
  change (∫ t in (0:ℝ)..1, (t^(-(3/4):ℝ)-t^(1/4:ℝ))+(1/2:ℝ)*t^(5/4:ℝ)) = _
  rw [intervalIntegral.integral_add (a.sub b) c', intervalIntegral.integral_sub a b,
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(3/4))),
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 1/4)),
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 5/4))]
  norm_num [Real.one_rpow, Real.zero_rpow]

theorem gamma_quarter_lt : Real.Gamma (1/4) < 19/5 := by
  have i : IntegrableOn gammaIntegrand (Ioi (0:ℝ)) := by
    unfold gammaIntegrand
    simpa only [show (1/4:ℝ)-1 = -(3/4) by norm_num] using
      (Real.GammaIntegral_convergent (s:=1/4) (by norm_num))
  have l : IntegrableOn gammaIntegrand (Ioc (0:ℝ) 1) := i.mono_set Ioc_subset_Ioi_self
  have r : IntegrableOn gammaIntegrand (Ioi (1:ℝ)) := i.mono_set
    (Ioi_subset_Ioi (by norm_num))
  have p := integral_gamma_majorant
  have upperNear := setIntegral_mono_on l ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (0:ℝ) ≤ 1)).1 p.1) measurableSet_Ioc (fun _ h => gamma_majorant_near h.1)
  have nearBound : (∫ t in Ioc (0:ℝ) 1, gammaIntegrand t) ≤ 4-4/5+2/9 := by
    apply upperNear.trans_eq
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), p.2]
  have upperTail := setIntegral_mono_on r (integrableOn_exp_neg_Ioi 1) measurableSet_Ioi
    (fun _ h => gamma_majorant_tail h)
  rw [integral_exp_neg_Ioi] at upperTail
  have expTail : Real.exp (-(1:ℝ)) < 3/8 := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  have definition : Real.Gamma (1/4) = ∫ t in Ioi (0:ℝ), gammaIntegrand t := by
    rw [Real.Gamma_eq_integral (by norm_num : (0:ℝ)<1/4)]
    unfold gammaIntegrand
    norm_num
  rw [definition, ← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi l r]
  linarith

theorem hempelK_pos : 0 < hempelK := by
  unfold hempelK
  have g := Real.Gamma_pos_of_pos (s:=1/4) (by norm_num)
  positivity

theorem hempelK_lt : hempelK < 11/2 := by
  unfold hempelK
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<4*Real.pi^2)).2
  have g := pow_lt_pow_left₀ gamma_quarter_lt
    (Real.Gamma_pos_of_pos (s:=1/4) (by norm_num)).le (by decide : (4:ℕ) ≠ 0)
  have p := pow_lt_pow_left₀ Real.pi_gt_d2 (by norm_num) (by decide : (2:ℕ) ≠ 0)
  norm_num at g p
  linarith

private theorem log_ratio_bounds : 527/1000 < Real.log (39/23) ∧ Real.log (39/23)<53/100 := by
  have low := Real.sum_range_le_log_div (x:=8/31) (by norm_num) (by norm_num) 2
  have high := Real.log_div_le_sum_range_add (x:=8/31) (by norm_num) (by norm_num) 3
  rw [show (1+(8/31:ℝ))/(1-8/31)=39/23 by norm_num] at low high
  norm_num [Finset.sum_range_succ] at low high
  constructor <;> linarith

private theorem log39_lower : 366/100 < Real.log 39 := by
  have low := Real.sum_range_le_log_div (x:=7/71) (by norm_num) (by norm_num) 2
  rw [show (1+(7/71:ℝ))/(1-7/71)=39/32 by norm_num] at low
  norm_num [Finset.sum_range_succ] at low
  have eq : Real.log 39 = 5*Real.log 2+Real.log (39/32) := by
    conv_lhs => rw [show (39:ℝ)=2^5*(39/32) by norm_num]
    rw [Real.log_mul (by norm_num : (2:ℝ)^5≠0) (by norm_num), Real.log_pow]
    norm_num
  rw [eq]
  linarith [Real.log_two_gt_d9]

private def annularComplement : ℝ := Real.pi * Real.log (39/23) / Real.log 39

private theorem annular_sin_identity :
    Real.sin (Real.pi * Real.log 23 / Real.log 39) = Real.sin annularComplement := by
  have logPos : 0 < Real.log 39 := by linarith [log39_lower]
  have phase : Real.pi * Real.log 23 / Real.log 39 = Real.pi-annularComplement := by
    unfold annularComplement
    rw [Real.log_div (by norm_num : (39:ℝ) ≠ 0) (by norm_num : (23:ℝ) ≠ 0)]
    field_simp [logPos.ne']
    ring
  rw [phase, Real.sin_pi_sub]

private theorem complement_range : 0 < annularComplement ∧ annularComplement < 1/2 := by
  have logPos : 0 < Real.log 39 := by linarith [log39_lower]
  have numPos : 0 < Real.log (39/23) := by linarith [log_ratio_bounds.1]
  constructor
  · unfold annularComplement
    positivity
  · unfold annularComplement
    apply (div_lt_iff₀ logPos).2
    have h := mul_lt_mul_of_pos_left log_ratio_bounds.2 Real.pi_pos
    linarith [Real.pi_lt_d4, log39_lower]

private theorem sin_complement_lower :
    (23/24)*annularComplement ≤ Real.sin annularComplement := by
  obtain ⟨p,q⟩ := complement_range
  have sq : annularComplement^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ p.le q.le 2
  have cube := mul_le_mul_of_nonneg_left sq p.le
  nlinarith [Real.sin_ge_sub_cube p.le]

theorem annularB_pos : 0 < annularB := by
  have dpos : 0 < Real.log 39 := by linarith [log39_lower]
  have spos : 0 < Real.sin annularComplement :=
    lt_of_lt_of_le (mul_pos (by norm_num) complement_range.1) sin_complement_lower
  unfold annularB
  rw [annular_sin_identity]
  positivity

theorem annularB_lt : annularB < 2 := by
  have dpos : 0 < Real.log 39 := by linarith [log39_lower]
  have spos : 0 < Real.sin annularComplement :=
    lt_of_lt_of_le (mul_pos (by norm_num) complement_range.1) sin_complement_lower
  unfold annularB
  rw [annular_sin_identity]
  apply (div_lt_iff₀ spos).2
  apply (div_lt_iff₀ dpos).2
  have m := mul_le_mul_of_nonneg_right sin_complement_lower dpos.le
  have eq : 23/24*annularComplement*Real.log 39 = 23/24*Real.pi*Real.log (39/23) := by
    unfold annularComplement
    field_simp [dpos.ne']
  rw [eq] at m
  have margin := mul_lt_mul_of_pos_left log_ratio_bounds.1 Real.pi_pos
  linarith [Real.pi_pos]

end
end KiwiLean.R400.FixedBoundaryConstants
