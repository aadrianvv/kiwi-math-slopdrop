import KiwiLean.R033.SecondPhysicalEvent
import KiwiLean.R033.PhysicalShiftedNegativeAdvance
import KiwiLean.R033.PhysicalConfigTags

/-! A favorable negative mean permits a deterministic error in the
centered tests. The alternating tests cost a bounded geometric sum.
The two other tests can tolerate a bound proportional to the degree. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

def secondDriftScale (n : ℕ) (sg : Bool) : ℝ := if sg then 1 else n+1

def secondDriftCharge (n : ℕ) (μ : ℝ) (sg : Bool) (t : ℝ) :=
  (sqrt 2 * μ * 2) * secondDriftScale n sg * blockProfile (log 2) t

theorem secondDriftScale_pos (n : ℕ) (sg : Bool) : 0 < secondDriftScale n sg := by
  cases sg <;> simp [secondDriftScale]; positivity

theorem secondDriftCharge_nonneg {μ : ℝ} (mp : 0 ≤ μ) (n : ℕ) (sg : Bool) (t : ℝ) :
    0 ≤ secondDriftCharge n μ sg t :=
  mul_nonneg (mul_nonneg (by positivity) (secondDriftScale_pos ..).le) (blockProfile_positive ..).le

theorem second_drift_polynomial {x : ℝ} (xp : 0 ≤ x) (xu : x ≤ 1) (n : ℕ) (sg : Bool) :
    (∑ j ∈ range (n+1), ((if sg then -1 else 1)*x)^j) ≤ 2 * secondDriftScale n sg := by
  cases sg with
  | false =>
    simp only [secondDriftScale,ite_false,Bool.false_eq_true,one_mul]
    apply (Finset.sum_le_sum (g:=fun _ => (1:ℝ))
      (fun i (_ : i ∈ range (n+1)) => pow_le_one₀ xp xu)).trans
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one]
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  | true =>
    simp only [secondDriftScale,ite_true,neg_one_mul,mul_one]
    have low : -1 ≤ (-x)^(n+1) := (abs_le.mp (show |(-x)^(n+1)| ≤ 1 by
      rw [abs_pow,abs_neg,abs_of_nonneg xp]; exact pow_le_one₀ xp xu)).1
    have le := geom_sum_mul_neg (-x) (n+1)
    apply le_of_mul_le_mul_right _ (by linarith only [xp] : 0 < 1 - -x)
    rw [le]
    linarith only [xp,low]

theorem second_drift_clock {n : ℕ} (even : Even n) (v : ℕ → ℝ) {μ : ℝ} (mp : 0 ≤ μ)
    (pass : ∀ x : ℝ, (kac (n+1) (fun i => v i - μ)).eval x ≤ 0)
    (rev sg : Bool) {t : ℝ} (ht : log 2 ≤ t) :
    shiftedKacRead (n+1) (if rev then fun i => v (n-i) else v) (if sg then -1 else 1) t
      ≤ secondDriftCharge n μ sg t := by
  let u := if rev then fun i => v (n-i) else v
  have eq : (if rev then fun i => v (n-i)-μ else fun i => v i-μ) =
      fun i => u i-μ := by cases rev <;> rfl
  have neg := all_negative_shifted_Kac even (fun i => v i-μ) pass rev sg t
  rw [eq,shiftedKacRead_actual,shift_eval_sub,mul_sub] at neg
  have geom := second_drift_polynomial (exp_pos (-exp (-t))).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)) n sg
  have upper : pulse t 2 ≤ sqrt 2 * blockProfile (log 2) t := by
    rw [pulse,blockProfile,ite_eq_left ht]
    apply (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (by have := exp_pos (-t); linarith))).trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith only [log_nonneg (show (1:ℝ) ≤ 2 by norm_num)])) (sqrt_nonneg _)
  rw [shiftedKacRead_actual]
  apply (sub_nonpos.mp neg).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left geom mp)
    (pulse_nonneg ..)).trans
  exact (mul_le_mul_of_nonneg_right upper (mul_nonneg mp
    (mul_nonneg (by norm_num) (secondDriftScale_pos ..).le))).trans_eq
      (by unfold secondDriftCharge; ring)

#print axioms second_drift_polynomial
#print axioms second_drift_clock
end KiwiLean.R033
