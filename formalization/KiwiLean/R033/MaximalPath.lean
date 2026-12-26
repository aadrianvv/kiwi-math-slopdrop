import KiwiLean.R033.PositiveDrift
/-! An elementary pathwise L² maximal inequality with an explicit
predictable correction. Its expectation vanishes for independent centered
letters, so no extra moments or maximal-coupling hypothesis are needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Real
def runAbs (u:ℕ→ℝ):ℕ→ℝ
  | 0=>0
  | n+1=>max (runAbs u n) |pref u (n+1)|
def direction (x:ℝ):ℝ:=if 0≤x then 1 else -1
def bet (u:ℕ→ℝ) (i:ℕ):ℝ:=runAbs u i*direction (pref u i)
theorem pref_succ (u:ℕ→ℝ) (n:ℕ):pref u (n+1)=pref u n+u n:=sum_range_succ u n
theorem runAbs_nonneg (u:ℕ→ℝ) (n:ℕ):0≤runAbs u n:=by cases n with
  | zero=>rfl
  | succ n=>exact (abs_nonneg _).trans (le_max_right _ _)
theorem pref_le_runAbs (u:ℕ→ℝ) {j n:ℕ} (hj:j≤n):|pref u j|≤runAbs u n:=by
  induction n with
  | zero=>simp [Nat.eq_zero_of_le_zero hj,runAbs,pref]
  | succ n ih=>
    rcases Nat.eq_or_lt_of_le hj with rfl|h
    · exact le_max_right _ _
    · exact (ih (Nat.le_of_lt_succ h)).trans (le_max_left _ _)
theorem runAbs_le (u:ℕ→ℝ) (n:ℕ):runAbs u n≤∑i∈range n,|u i|:=by
  induction n with
  | zero=>simp [runAbs]
  | succ n ih=>
    change max _ _≤_
    apply max_le
    · rw [sum_range_succ];exact ih.trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact abs_sum_le_sum_abs _ _
theorem direction_slope (x y:ℝ):|x|+direction x*y≤|x+y|:=by
  by_cases h:0≤x
  · rw [abs_of_nonneg h,direction,ite_eq_left h,one_mul];exact le_abs_self _
  · rw [abs_of_neg (lt_of_not_ge h),direction,ite_eq_right h,neg_one_mul,←neg_add]
    exact neg_le_abs _
theorem maximal_step (u:ℕ→ℝ) (n:ℕ):
    (runAbs u n)^2≤2*(runAbs u n)*|pref u n|-2*∑i∈range n,bet u i*u i:=by
  induction n with
  | zero=>simp [runAbs,pref]
  | succ n ih=>
    have hM:=runAbs_nonneg u n
    have convex:|pref u n|+direction (pref u n)*u n≤|pref u (n+1)|:=by
      rw [pref_succ];exact direction_slope _ _
    have gain:=mul_le_mul_of_nonneg_left convex hM
    rw [runAbs,sum_range_succ]
    unfold bet at *
    rcases le_total |pref u (n+1)| (runAbs u n) with small|large
    · rw [max_eq_left small];nlinarith only [ih,gain]
    · rw [max_eq_right large];nlinarith only [ih,gain,sq_nonneg (|pref u (n+1)|-runAbs u n)]
theorem maximal_path (u:ℕ→ℝ) (n:ℕ):
    (runAbs u n)^2≤4*(pref u n)^2-4*∑i∈range n,bet u i*u i:=by
  nlinarith only [maximal_step u n,sq_nonneg (runAbs u n-2*|pref u n|),sq_abs (pref u n)]
theorem pref_data {u v:ℕ→ℝ} {n:ℕ} (eq:∀j,j < n → u j=v j):pref u n=pref v n:=
  sum_congr rfl fun j hj=>eq j (mem_range.mp hj)
theorem runAbs_data {u v:ℕ→ℝ} {n:ℕ} (eq:∀j,j < n → u j=v j):runAbs u n=runAbs v n:=by
  induction n with
  | zero=>rfl
  | succ k ih=>rw [runAbs,runAbs,ih (fun j hj=>eq j (Nat.lt_succ_of_lt hj)),pref_data eq]
theorem bet_data {u v:ℕ→ℝ} {n:ℕ} (eq:∀j,j < n → u j=v j):bet u n=bet v n:=by rw [bet,bet,pref_data eq,runAbs_data eq]
theorem runAbs_meas (n:ℕ):Measurable (fun u:ℕ→ℝ=>runAbs u n):=by
  induction n with
  | zero=>exact measurable_const
  | succ k ih=>
    change Measurable (fun u:ℕ→ℝ=>max (runAbs u k) |pref u (k+1)|)
    apply Measurable.max ih;unfold pref;fun_prop
theorem bet_meas (n:ℕ):Measurable (fun u:ℕ→ℝ=>bet u n):=by
  unfold bet;apply Measurable.mul (runAbs_meas n)
  have pm:Measurable (fun u:ℕ→ℝ=>pref u n):=by unfold pref;fun_prop
  unfold direction;exact Measurable.ite (measurableSet_le measurable_const pm) measurable_const measurable_const
#print axioms maximal_path
end KiwiLean.R033
