module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The exact baseline transverse trapezoid

R402 §2, equations (5) and (6). The length of a horizontal level of
the profile min(r+1,b,k−r+1) is exactly k+1−2t. Summing these
levels gives b(k−b+2). Reflection makes the weight r+1 average
exactly (k+2)/2. If b is at least a quarter of k+2, this already
contradicts the strict upper half-rank bound.
-/

namespace KiwiLean.R402.BaselineJetNumerics

open scoped BigOperators

def profile (k b r : ℕ) : ℕ := min (r+1) (min b (k-r+1))

def baselineSum (k b : ℕ) : ℕ := ∑ r ∈ Finset.range (k+1), (r+1) * profile k b r

private theorem profile_reflect {k b r : ℕ} (within : r≤k) :
    profile k b (k-r) = profile k b r := by
  unfold profile
  rw [Nat.sub_sub_self within]
  omega

private theorem layer_count {k b r : ℕ} :
    profile k b r = ∑ t ∈ Finset.range b, if t≤r ∧ t≤k-r then 1 else 0 := by
  classical
  have levels : (Finset.range b).filter (fun t => t≤r ∧ t≤k-r) = Finset.range (profile k b r) := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_range,profile]
    omega
  rw [← Finset.sum_filter,levels]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,mul_one]

private theorem layer_width {k b t : ℕ} (cutoff : 2*b≤k+2) (ht : t<b) :
    (∑ r ∈ Finset.range (k+1), if t≤r ∧ t≤k-r then 1 else 0) = k+1-2*t := by
  classical
  have geom : (Finset.range (k+1)).filter (fun r => t≤r ∧ t≤k-r) = Finset.Icc t (k-t) := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter,geom]
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,Nat.card_Icc]
  omega

/-- The unweighted trapezoid area by exact horizontal level widths. -/
theorem sum_profile {k b : ℕ} (cutoff : 2*b≤k+2) :
    (∑ r ∈ Finset.range (k+1), profile k b r) = b*(k+2-b) := by
  simp_rw [layer_count]
  rw [Finset.sum_comm]
  have levels : (∑ t ∈ Finset.range b, ∑ r ∈ Finset.range (k+1),
      if t≤r ∧ t≤k-r then 1 else 0) = ∑ t ∈ Finset.range b, (k+1-2*t) :=
    Finset.sum_congr rfl (fun _ ht => layer_width cutoff (Finset.mem_range.mp ht))
  rw [levels]
  have restore : (∑ t ∈ Finset.range b, (k+1-2*t)) + (∑ t ∈ Finset.range b, 2*t) = b*(k+1) := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ t ∈ Finset.range b, ((k+1-2*t)+2*t)) = ∑ _t ∈ Finset.range b, (k+1) := by
        apply Finset.sum_congr rfl
        intro t ht
        have t_lt := Finset.mem_range.mp ht
        omega
      _ = b*(k+1) := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
  have slope : (∑ t ∈ Finset.range b, 2*t) = b*(b-1) := by
    rw [← Finset.mul_sum,mul_comm,Finset.sum_range_id_mul_two]
  have area : b*(k+2-b)+b*(b-1) = b*(k+1) := by
    by_cases zero : b=0
    · simp [zero]
    · rw [← Nat.mul_add]
      congr 1
      omega
  rw [slope] at restore
  exact Nat.add_right_cancel (restore.trans area.symm)

/-- Twice the exact weighted sum in (5), avoiding division on ℕ. -/
theorem double_baseline_sum {k b : ℕ} (cutoff : 2*b≤k+2) :
    2*baselineSum k b = (k+2)*b*(k+2-b) := by
  have reflect :
      baselineSum k b = ∑ r ∈ Finset.range (k+1), (k-r+1)*profile k b r := by
    unfold baselineSum
    rw [← Finset.sum_range_reflect (fun r => (r+1)*profile k b r) (k+1)]
    apply Finset.sum_congr rfl
    intro r hr
    have within : r≤k := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    rw [Nat.add_sub_cancel,profile_reflect within]
  calc
    2*baselineSum k b = baselineSum k b + baselineSum k b := two_mul _
    _ = ∑ r ∈ Finset.range (k+1), ((r+1)+(k-r+1))*profile k b r := by
      conv_lhs => arg 2; rw [reflect]
      unfold baselineSum
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => (add_mul _ _ _).symm)
    _ = (k+2) * (∑ r ∈ Finset.range (k+1), profile k b r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have within : r≤k := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      rw [show r+1+(k-r+1)=k+2 by omega]
    _ = (k+2)*b*(k+2-b) := by rw [sum_profile cutoff,mul_assoc]

private theorem six_choose (k : ℕ) :
    6*(k+3).choose 3 = (k+3)*(k+2)*(k+1) := by
  have h := (Nat.descFactorial_eq_factorial_mul_choose (k+3) 3).symm
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.descFactorial_succ, Nat.descFactorial_zero] at h
  norm_num at h
  rw [h]
  ring

/-- If b≥(k+2)/4, the baseline alone is strictly larger than
the dimension budget allowed by (2). -/
theorem baseline_large_order {k b : ℕ} (cutoff : 2*b≤k+2) (large : k+2≤4*b) :
    (k+3).choose 3 < 2*baselineSum k b := by
  rw [double_baseline_sum cutoff]
  let z : ℤ := (k : ℤ)+2
  let y : ℤ := b
  have zpos : 0 < z := by dsimp [z]; positivity
  have largeZ : z≤4*y := by dsimp [z,y]; exact_mod_cast large
  have cutoffZ : 2*y≤z := by dsimp [z,y]; exact_mod_cast cutoff
  have split : 0 ≤ (4*y-z)*(3*z-4*y) := mul_nonneg (by omega) (by omega)
  have product : 3*z*z ≤ 16*y*(z-y) := by nlinarith only [split]
  have scaled := mul_le_mul_of_nonneg_left product (by positivity : 0 ≤ 6*z)
  have gap : 0 < 2*z^3+16*z := by positivity
  have cubic : (z+1)*z*(z-1) < 6*(z*y*(z-y)) := by nlinarith only [scaled,gap]
  have exactChoose : 6*((k+3).choose 3 : ℤ) = (z+1)*z*(z-1) := by
    have h : 6*((k+3).choose 3 : ℤ) = ((k : ℤ)+3)*((k : ℤ)+2)*((k : ℤ)+1) := by
      exact_mod_cast six_choose k
    rw [h]
    dsimp [z]
    ring
  have want : ((k+3).choose 3 : ℤ) < z*y*(z-y) := by omega
  have move : ((k+2-b : ℕ) : ℤ) = z-y := by
    rw [Nat.cast_sub (by omega : b≤k+2)]
    simp only [z,y,Nat.cast_add,Nat.cast_ofNat]
  exact_mod_cast (show ((k+3).choose 3 : ℤ) < ((k+2)*b*(k+2-b) : ℕ) by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,move,z,y] using want)

/-- The precise rephrasing of (6) carried to the small-order branch. -/
theorem order_lt_quarter_of_strict_budget {k b eRank : ℕ}
    (cutoff : 2*b≤k+2) (baseline : baselineSum k b ≤ eRank)
    (strictBudget : 2*eRank < (k+3).choose 3) : 4*b < k+2 := by
  by_contra! large
  exact (not_lt_of_ge (Nat.mul_le_mul_left 2 baseline))
    ((baseline_large_order cutoff large).trans' strictBudget)

end KiwiLean.R402.BaselineJetNumerics
