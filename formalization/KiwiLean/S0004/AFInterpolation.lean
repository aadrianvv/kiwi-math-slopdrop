import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the adjacent Alexandrov–Fenchel inequalities to the full multiplicative
interpolation of endpoint mixed volumes. Positivity is an explicit hypothesis:
nonnegative log-concave sequences by themselves may have internal zero gaps. -/
namespace KiwiLean.S0004

open scoped BigOperators

/-- A common positive scale fits finitely many nonnegative rows below strictly
positive ceilings. The expression works on an empty index set as well. -/
theorem exists_positive_common_scale {ι : Type*} [Fintype ι] (w U : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hU : ∀ i, 0<U i) :
    ∃ c : ℝ, 0<c ∧ ∀ i, w i * c < U i := by
  let B : ℝ := 1 + ∑ j, w j / U j
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => div_nonneg (hw j) (hU j).le)
  refine ⟨B⁻¹,inv_pos.mpr hB,fun i => ?_⟩
  have hi : w i / U i ≤ ∑ j, w j / U j :=
    Finset.single_le_sum (f:=fun j => w j / U j) (fun j _ => div_nonneg (hw j) (hU j).le) (Finset.mem_univ _)
  have H := (div_lt_iff₀ (hU i)).mp (show w i / U i < B by dsimp [B]; linarith)
  rw [← div_eq_mul_inv,div_lt_iff₀ hB,mul_comm]
  exact H

/-- The sublevel minimum of a positive finite log-concave sequence is attained
at an endpoint. Its leftmost global minimizer cannot sit strictly below both ends. -/
lemma logConcave_endpoint_min (a : ℕ → ℝ) (m : ℕ) (ha : ∀ i ≤ m, 0 < a i)
    (hAF : ∀ i, i+2 ≤ m → a i * a (i+2) ≤ a (i+1)^2)
    {t : ℝ} (h0 : t ≤ a 0) (hm : t ≤ a m) (k : ℕ) (hk : k≤m) : t ≤ a k := by
  classical
  by_contra! hbad
  obtain ⟨i,hi,hmin⟩ := (Finset.range (m+1)).exists_min_image a ⟨0,by simp⟩
  have he : ∃ n, n ≤ m ∧ a n = a i := ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),rfl⟩
  let j := Nat.find he
  have hj : j ≤ m ∧ a j = a i := Nat.find_spec he
  have hJ (n : ℕ) (hn : n≤m) : a j ≤ a n := hj.2.trans_le (hmin n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  have hlow : a j < t := (hJ k hk).trans_lt hbad
  have hjne : j ≠ 0 := by intro h; rw [h] at hlow; exact hlow.not_ge h0
  have hjm : j < m := lt_of_le_of_ne hj.1 (by intro h; rw [h] at hlow; exact hlow.not_ge hm)
  have hneq : a (j-1) ≠ a j := by
    intro H
    exact (Nat.find_min he (show j-1<j by omega)) ⟨by omega,H.trans hj.2⟩
  have hprev : a j < a (j-1) := lt_of_le_of_ne (hJ (j-1) (by omega)) hneq.symm
  have hnext := hJ (j+1) (by omega)
  have contrad : a j*a j < a (j-1)*a (j+1) :=
    (mul_lt_mul_of_pos_right hprev (ha _ hj.1)).trans_le
      (mul_le_mul_of_nonneg_left hnext (ha (j-1) (by omega)).le)
  have H := hAF (j-1) (by omega)
  rw [show j-1+2=j+1 by omega,show j-1+1=j by omega,pow_two] at H
  exact contrad.not_ge H

/-- A positive log-concave sequence dominates every geometric sequence below
its two endpoints. This uses only adjacent inequalities, never a global AF assumption. -/
theorem logConcave_geometric_bound (a : ℕ → ℝ) (m : ℕ) (ha : ∀ i ≤ m, 0 < a i)
    (hAF : ∀ i, i+2 ≤ m → a i * a (i+2) ≤ a (i+1)^2)
    {t q : ℝ} (hq : 0<q) (h0 : t ≤ a 0) (hm : t*q^m ≤ a m) (k : ℕ) (hk : k≤m) :
    t*q^k ≤ a k := by
  let v (i : ℕ) := a i / q^i
  have hv (i : ℕ) (hi : i≤m) : 0<v i := div_pos (ha i hi) (pow_pos hq _)
  have hV (i : ℕ) (hi : i+2≤m) : v i * v (i+2) ≤ v (i+1)^2 := by
    change (a i / q^i)*(a (i+2)/q^(i+2)) ≤ (a (i+1)/q^(i+1))^2
    rw [div_mul_div_comm,div_pow]
    have he : q^i * q^(i+2) = (q^(i+1))^2 := by simp only [pow_succ]; ring
    rw [he]
    exact div_le_div_of_nonneg_right (hAF i hi) (sq_nonneg _)
  have h := logConcave_endpoint_min v m hv hV (show t ≤ v 0 by simpa [v] using h0)
    ((le_div_iff₀ (pow_pos hq m)).mpr hm) k hk
  exact (le_div_iff₀ (pow_pos hq k)).mp h

/-- The geometric lower bound with the actual `m`th roots at the two ends,
ready for the binomial mixed-volume expansion. -/
theorem adjacent_AF_interpolation (a : ℕ → ℝ) (m : ℕ) (ha : ∀ i ≤ m, 0 < a i)
    (hAF : ∀ i, i+2 ≤ m → a i * a (i+2) ≤ a (i+1)^2)
    {A B : ℝ} (hA : 0<A) (hB : 0<B) (h0 : A^m ≤ a 0) (hm : B^m ≤ a m)
    (k : ℕ) (hk : k≤m) : A^(m-k)*B^k ≤ a k := by
  have qpos := div_pos hB hA
  have cancel (n : ℕ) : A^n*(B/A)^n = B^n := by
    rw [← mul_pow,mul_comm A (B/A),div_mul_cancel₀ B hA.ne']
  have H := logConcave_geometric_bound a m ha hAF qpos h0 (by rw [cancel]; exact hm) k hk
  calc
    _ = A^(m-k)*(A^k*(B/A)^k) := by rw [cancel]
    _ = A^m*(B/A)^k := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hk]
    _ ≤ _ := H

#print axioms logConcave_geometric_bound
#print axioms adjacent_AF_interpolation

end KiwiLean.S0004
