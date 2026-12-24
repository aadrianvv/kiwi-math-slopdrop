import KiwiLean.R552.Imbalance
import Mathlib.Analysis.Complex.Exponential

/-!
# Balancing arbitrary endpoint deletions

The deletion totals on the two sides of the blocks need not coincide.
An interval interpolation suffices instead of picking a particular
rounding rule: split the budgets with each new coordinate between its
two old values. Binomial log-concavity makes the product no smaller.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Nat
namespace KiwiLean.R552.Sparse

private lemma balance_factor {x y u v : ℕ} (h : x+y = u+v) (hu : x ≤ u) (hv : x ≤ v)
    (k : ℕ) : (x-k)*(y-k) ≤ (u-k)*(v-k) := by
  by_cases hk : k ≤ x
  · have h' : (x-k)+(y-k) = (u-k)+(v-k) := by omega
    have hu' : x-k ≤ u-k := by omega
    have hv' : x-k ≤ v-k := by omega
    nlinarith
  · rw [Nat.sub_eq_zero_of_le (by omega : x ≤ k),zero_mul]
    exact Nat.zero_le _

lemma choose_balance {x y u v : ℕ} (h : x+y = u+v) (hu : x ≤ u) (hv : x ≤ v)
    (k : ℕ) : x.choose k * y.choose k ≤ u.choose k * v.choose k := by
  have he : x.descFactorial k * y.descFactorial k ≤ u.descFactorial k * v.descFactorial k := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Nat.descFactorial_succ]
      rw [mul_mul_mul_comm,mul_mul_mul_comm (u-k)]
      exact Nat.mul_le_mul (balance_factor h hu hv k) ih
  simp only [Nat.descFactorial_eq_factorial_mul_choose] at he
  rw [mul_mul_mul_comm,mul_mul_mul_comm (k !) (u.choose k)] at he
  exact Nat.le_of_mul_le_mul_left he (by positivity)

lemma deletion_balance {d a b u v : ℕ} (ha : a ≤ d) (hb : b ≤ d)
    (h : a+b = u+v) (hu : min a b ≤ u) (hv : min a b ≤ v) (k : ℕ) :
    (d-a).choose k * (d-b).choose k ≤ (d-u).choose k * (d-v).choose k := by
  rcases le_total b a with hba | hab
  · apply choose_balance <;> omega
  · rw [mul_comm]
    apply choose_balance <;> omega

/-- The two new deletion vectors have the prescribed sum. Every
coordinate remains between its two original values. -/
theorem equal_budgets {ι : Type*} [Fintype ι] {a b : ι → ℕ} {h : ℕ}
    (ht : ∑ i, (a i + b i) = 2*h) :
    ∃ u v : ι → ℕ, (∑ i, u i = h) ∧ (∑ i, v i = h) ∧
      ∀ i, a i + b i = u i + v i ∧ min (a i) (b i) ≤ u i ∧ min (a i) (b i) ≤ v i := by
  classical
  let m := fun i => min (a i) (b i)
  let r := fun i => a i + b i - 2*m i
  have he (i) : a i + b i = 2 * m i + r i := by unfold r m; omega
  have ht' : 2 * (∑ i, m i) + ∑ i, r i = 2*h := by
    simp_rw [he] at ht
    simpa only [sum_add_distrib,← mul_sum] using ht
  obtain ⟨x,hx,hxs⟩ := Profile.split_sum (l := r) (p := h - ∑ i, m i) (by omega)
  let u := fun i => m i + x i
  let v := fun i => m i + (r i - x i)
  have he' (i) : a i + b i = u i + v i := by
    rw [he]
    have hi : x i ≤ r i := hx i
    unfold u v
    omega
  have hu : ∑ i, u i = h := by
    unfold u
    rw [sum_add_distrib,hxs]
    omega
  have hv : ∑ i, v i = h := by
    simp_rw [he'] at ht
    rw [sum_add_distrib,hu] at ht
    omega
  exact ⟨u,v,hu,hv,fun i => ⟨he' i,Nat.le_add_right _ _,Nat.le_add_right _ _⟩⟩

lemma exp_factorial (n : ℕ) : ((n : ℝ) / Real.exp 1)^n ≤ (n ! : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
  have hn : Real.exp (n : ℝ) = Real.exp 1 ^ n := by simp
  rw [hn,div_le_iff₀ (by positivity)] at h
  rw [div_pow,div_le_iff₀ (by positivity),mul_comm]
  exact h

/-- A direct lower bound for the falling factorial. If the last factor
is too small, divide the full factorial lower bound by the short tail
instead of comparing geometric means. -/
theorem descending_bound {d a : ℕ} (hd : 0 < d) (ha : a ≤ d) :
    ((d : ℝ) / Real.exp 1)^a ≤ (d.descFactorial a : ℝ) := by
  let x := (d : ℝ) / Real.exp 1
  have hx : 0 < x := by unfold x; positivity
  rcases le_total x ((d-a : ℕ) : ℝ) with h | h
  · have hy : x ≤ ((d+1-a : ℕ) : ℝ) :=
      h.trans (by exact_mod_cast (show d-a ≤ d+1-a by omega))
    exact (pow_le_pow_left₀ hx.le hy a).trans (by exact_mod_cast Nat.pow_sub_le_descFactorial d a)
  · have hu : ((d-a)! : ℝ) ≤ x^(d-a) :=
      le_trans (by exact_mod_cast Nat.factorial_le_pow (d-a) :
        ((d-a)! : ℝ) ≤ ((d-a : ℕ) : ℝ)^(d-a)) (pow_le_pow_left₀ (by positivity) h _)
    apply le_of_mul_le_mul_left _ (pow_pos hx (d-a))
    rw [← pow_add,Nat.sub_add_cancel ha]
    refine le_trans (exp_factorial d) ?_
    have he : ((d-a)! : ℝ) * (d.descFactorial a : ℝ) = d ! := by
      exact_mod_cast Nat.factorial_mul_descFactorial ha
    rw [← he]
    exact mul_le_mul_of_nonneg_right hu (by positivity)

#print axioms equal_budgets
#print axioms descending_bound
end KiwiLean.R552.Sparse
