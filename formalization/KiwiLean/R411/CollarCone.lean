import KiwiLean.R411.CollarTerms

/-! # The polynomial cone for the initial interval

Every oriented product has the same kth-jet sign at zero. Hence the
absolute comparison extends to arbitrary nonnegative combinations.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Polynomial Finset

inductive Cone (n : ℕ) (b : ℝ) : ℝ[X] → Prop
  | zero : Cone n b 0
  | basis {m : ℕ} {z : ℕ → ℝ} (hc : Capped n b m z) :
      Cone n b (((-1:ℝ)^m) • term m z)
  | add {p q : ℝ[X]} (hp : Cone n b p) (hq : Cone n b q) : Cone n b (p+q)
  | smul {p : ℝ[X]} {c : ℝ} (hc : 0 ≤ c) (hp : Cone n b p) : Cone n b (c • p)

variable {n k m : ℕ} {b d : ℝ} {z : ℕ → ℝ} {p q : ℝ[X]}

theorem term_sign (hz : ∀ i < m, 0 ≤ z i) (k : ℕ) :
    0 ≤ (-1:ℝ)^k * ((-1:ℝ)^m * (term m z).coeff k) := by
  induction m generalizing k with
  | zero => cases k <;> simp [term,coeff_one]
  | succ m ih =>
    have hh := ih (fun i hi => hz i (by omega))
    have ht (j : ℕ) := mul_nonneg (hh j) (hz m (by omega))
    rw [show term (m+1) z = term m z * (X-C (z m)) from prod_range_succ _ _,mul_sub,
      coeff_sub,coeff_mul_C,pow_succ (-1:ℝ) m]
    cases k with
    | zero =>
      rw [coeff_mul_X_zero]
      linarith only [ht 0]
    | succ k =>
      rw [coeff_mul_X,pow_succ]
      have he := ht (k+1)
      rw [pow_succ] at he
      linarith only [he,hh k]

theorem term_zero (hz : ∀ i < m, 0 ≤ z i) (k : ℕ) :
    |(derivative^[k] (term m z)).eval 0| =
      (-1:ℝ)^k * ((-1:ℝ)^m * (derivative^[k] (term m z)).eval 0) := by
  have he : 0 ≤ (-1:ℝ)^k * ((-1:ℝ)^m * (derivative^[k] (term m z)).eval 0) := by
    rw [←coeff_zero_eq_eval_zero,coeff_iterate_derivative,zero_add,nsmul_eq_mul]
    convert mul_nonneg (Nat.cast_nonneg (α := ℝ) (k.descFactorial k)) (term_sign hz k) using 1
    ring
  conv => rhs; rw [←abs_of_nonneg he,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

theorem derivative_add' (p q : ℝ[X]) (k : ℕ) :
    derivative^[k] (p+q) = derivative^[k] p + derivative^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',ih,map_add]

def ControlsTerms (n k : ℕ) (b d : ℝ) :=
  ∀ {m : ℕ} {z : ℕ → ℝ}, Capped n b m z →
    |(derivative^[k] (term m z)).eval d| ≤ |(derivative^[k] (term m z)).eval 0|

theorem Cone.control_of_terms (hb : 0 < b) (ht : ControlsTerms n k b d)
    (hc : Cone n b p) :
    |(derivative^[k] p).eval d| ≤ (-1:ℝ)^k * (derivative^[k] p).eval 0 := by
  induction hc with
  | zero => simp
  | @basis m z hc =>
    have hz (i : ℕ) (hi : i < m) := (le_min hb.le (grid_nonneg _)).trans (hc.2 i hi)
    rw [iterate_derivative_smul,eval_smul,eval_smul,smul_eq_mul,smul_eq_mul,abs_mul,
      abs_pow,abs_neg,abs_one,one_pow,one_mul,←term_zero hz k]
    exact ht hc
  | add hp hq ih ih' =>
    rw [derivative_add',eval_add,eval_add,mul_add]
    exact (abs_add_le _ _).trans (add_le_add ih ih')
  | smul hc hp ih =>
    rw [iterate_derivative_smul,eval_smul,eval_smul,smul_eq_mul,smul_eq_mul,abs_mul,
      abs_of_nonneg hc,mul_left_comm ((-1:ℝ)^k)]
    exact mul_le_mul_of_nonneg_left ih hc

theorem Cone.control (hk : 38 ≤ k) (hr : 4 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) (hd : d ∈ Set.Ioc 0 (distance n k))
    (hc : Cone n (adjustedWidth n k d) p) :
    |(derivative^[k] p).eval d| ≤ (-1:ℝ)^k * (derivative^[k] p).eval 0 := by
  have hb := hd.1.trans (adjusted_bounds (by omega) (by omega) hd).1
  exact hc.control_of_terms hb (fun h => term_bound hk hr range hd h)

#print axioms Cone.control
end KiwiLean.R411.Collar
