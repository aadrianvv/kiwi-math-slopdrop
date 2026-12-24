import KiwiLean.R011Ratios
import KiwiLean.R011Chart

namespace KiwiLean.R011

/-- The optimum for cross intersections of size `t` on `n` points. -/
def opt (n t : ℕ) : ℚ := if 2*t ≤ n+1 then 2^n * c t else (n.choose t : ℚ)

theorem opt_pos {n t : ℕ} (h : t ≤ n) : 0 < opt n t := by
  have hc := c_pos t
  have hn := Nat.choose_pos h
  unfold opt
  split <;> positivity

theorem opt_high {n t : ℕ} (h : 2*t ≤ n+1) : opt n t = 2^n * c t := by
  simp [opt,h]

/-- The sign change of the difference from doubling occurs at `n+1 = 2*t`. -/
private theorem choose_gap {n t : ℕ} (ht : t ≤ n+1) :
    (2*(n.choose t : ℚ) - ((n+1).choose t : ℚ)) * ((n : ℚ)+1) =
      ((n+1).choose t : ℚ) * ((n : ℚ)+1-2*(t : ℚ)) := by
  have eq := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq n t)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ht,Nat.cast_add,Nat.cast_one] at eq
  linarith

private theorem central_eq (t : ℕ) :
    (2 : ℚ)^(2*t) * c t = ((2*t).choose t : ℚ) := by
  rw [c,pow_mul,show (2 : ℚ)^2 = 4 by norm_num]
  field_simp

theorem opt_low {n t : ℕ} (h : n+1 ≤ 2*t) : opt n t = n.choose t := by
  rcases h.eq_or_lt with he|hl
  · have eq := central_eq t
    rw [← he,pow_succ] at eq
    have hg := choose_gap (n := n) (t := t) (by omega)
    have zero : (n : ℚ)+1-2*(t : ℚ) = 0 := sub_eq_zero.mpr (by exact_mod_cast he)
    rw [zero,mul_zero] at hg
    have e := (mul_eq_zero.mp hg).resolve_right (by positivity)
    rw [opt_high he.ge]
    linarith
  · simp [opt,hl.not_ge]

theorem opt_double_strict {n t : ℕ} (ht : t ≤ n+1) (h : n+2 ≤ 2*t) :
    2 * opt n t < opt (n+1) t := by
  rw [opt_low (by omega : n+1 ≤ 2*t),opt_low h]
  have neg : (n : ℚ)+1-2*(t : ℚ) < 0 :=
    sub_neg.mpr (by exact_mod_cast (show n+1 < 2*t by omega))
  have pos : 0 < ((n+1).choose t : ℚ) := by exact_mod_cast Nat.choose_pos ht
  apply sub_neg.mp
  apply neg_of_mul_neg_left _ (by positivity : 0 ≤ (n : ℚ)+1)
  rw [choose_gap ht]
  exact mul_neg_of_pos_of_neg pos neg

theorem opt_double (n t : ℕ) : 2 * opt n t ≤ opt (n+1) t := by
  by_cases h : 2*t ≤ n+1
  · rw [opt_high h,opt_high (by omega : 2*t ≤ n+1+1),pow_succ]
    exact le_of_eq (by ring)
  by_cases ht : t ≤ n+1
  · exact (opt_double_strict ht (by omega)).le
  rw [opt_low (by omega : n+1 ≤ 2*t),opt_low (by omega : n+1+1 ≤ 2*t),
    Nat.choose_eq_zero_of_lt (by omega : n < t),Nat.choose_eq_zero_of_lt (by omega : n+1 < t)]
  norm_num

private theorem choose_before {n t : ℕ} (h : n ≤ 2*t) :
    (n.choose t : ℚ) = opt n t := by
  rcases h.eq_or_lt with rfl|hl
  · rw [opt_high (by omega),central_eq]
  · exact (opt_low hl).symm

private theorem choose_after {n t : ℕ} (h : 2*t < n) :
    (n.choose t : ℚ) < opt n t := by
  induction n with
  | zero => omega
  | succ n ih =>
    have ht : t ≤ n+1 := by omega
    have pos : 0 < (n : ℚ)+1-2*(t : ℚ) := sub_pos.mpr (by exact_mod_cast h)
    have hp : 0 < ((n+1).choose t : ℚ) := by exact_mod_cast Nat.choose_pos ht
    have gap : ((n+1).choose t : ℚ) < 2*(n.choose t : ℚ) := by
      apply sub_pos.mp
      apply pos_of_mul_pos_left _ (by positivity : 0 ≤ (n : ℚ)+1)
      rw [choose_gap ht]
      exact mul_pos hp pos
    have prev : (n.choose t : ℚ) ≤ opt n t := by
      rcases le_or_gt n (2*t) with hn|hn
      · exact (choose_before hn).le
      · exact (ih hn).le
    exact gap.trans_le ((mul_le_mul_of_nonneg_left prev (by norm_num)).trans (opt_double n t))

theorem choose_le_opt (n t : ℕ) : (n.choose t : ℚ) ≤ opt n t := by
  rcases le_or_gt n (2*t) with hn|hn
  · exact (choose_before hn).le
  · exact (choose_after hn).le

theorem choose_eq_opt_iff {n t : ℕ} (_ht : t ≤ n) :
    (n.choose t : ℚ) = opt n t ↔ n ≤ 2*t :=
  ⟨fun h => le_of_not_gt (fun hn => (choose_after hn).ne h),choose_before⟩

theorem opt_attain {n t : ℕ} (ht : t ≤ n) :
    ∃ m ≤ n-t, opt n t = 2^m * ((n-m).choose t : ℚ) := by
  rcases le_or_gt n (2*t) with hn|hn
  · exact ⟨0,by omega,by simpa using (choose_before hn).symm⟩
  refine ⟨n-2*t,by omega,?_⟩
  rw [opt_high (by omega),show n-(n-2*t) = 2*t by omega,← central_eq,← mul_assoc,
    ← pow_add,show n-2*t+2*t = n by omega]

end KiwiLean.R011
