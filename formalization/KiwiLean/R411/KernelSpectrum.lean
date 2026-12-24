import KiwiLean.R411.KernelDerivatives

/-! # Spectral factorization on the imaginary axis

Interpolate `p(z)p(-z)` at zero and the `2n` roots of the two stable
factors. This gives the exact modulus needed for both norm estimates.
-/

namespace KiwiLean.R411

open Complex Polynomial
open scoped ComplexConjugate

variable {n : ℕ}

private noncomputable def polyDenom (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n+1), C (coeff n j : ℂ) * X^j

private theorem polyDenom_eval (n : ℕ) (z : ℂ) :
    (polyDenom n).eval z = complexDenom n z := by
  simp [polyDenom, complexDenom, Polynomial.eval_finsetSum]

private theorem polyDenom_degree (n : ℕ) : (polyDenom n).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  apply le_trans (natDegree_C_mul_le _ _)
  simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj)

private noncomputable def spectralNode (n : ℕ) : Option (Fin n ⊕ Fin n) → ℂ
  | none => 0
  | some (.inl j) => stableRoot n j.val
  | some (.inr j) => -stableRoot n j.val

private theorem spectralNode_injective (n : ℕ) : Function.Injective (spectralNode n) := by
  have hn (i : Fin n) : stableRoot n i.val ≠ 0 := by
    intro he
    have hh := stableRoot_re_neg i.isLt
    simp [he] at hh
  have hd (i j : Fin n) : stableRoot n i.val ≠ -stableRoot n j.val := by
    intro he
    have hh := stableRoot_re_neg i.isLt
    rw [he, neg_re] at hh
    linarith [stableRoot_re_neg j.isLt]
  rintro (_|⟨i|i⟩) (_|⟨j|j⟩) h <;> simp only [spectralNode] at h
  · rfl
  · exact (hn j h.symm).elim
  · exact (hn j (neg_eq_zero.mp h.symm)).elim
  · exact (hn i h).elim
  · rw [stableRoot_injective n h]
  · exact (hd i j h).elim
  · exact (hn i (neg_eq_zero.mp h)).elim
  · exact (hd j i h.symm).elim
  · rw [stableRoot_injective n (neg_injective h)]

theorem complexDenom_product (hn : 0 < n) (z : ℂ) :
    complexDenom n z * complexDenom n (-z) = 1 + (-1 : ℂ)^n * z^(2*n) := by
  let p := polyDenom n
  let q := (1 : ℂ[X]) + C ((-1 : ℂ)^n) * X^(2*n)
  have he (j : Fin n) : (1 : ℂ) + (-1 : ℂ)^n * (stableRoot n j.val)^(2*n) = 0 := by
    rw [stableRoot_pow hn, pow_succ, ← mul_assoc, ← mul_pow]
    simp
  have hp : p * p.comp (-X) = q := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (spectralNode_injective n)
    · intro i
      simp only [q, p, eval_mul, eval_comp, eval_neg, eval_X, polyDenom_eval, eval_add,
        eval_one, eval_C, eval_pow]
      rcases i with _|⟨j|j⟩
      · have hz : complexDenom n 0 = 1 := by
          unfold complexDenom
          rw [Finset.sum_range_succ']
          simp
        simp [spectralNode, hz, hn.ne']
      · rw [spectralNode, stableRoot_zero j.isLt, zero_mul, he j]
      · rw [spectralNode, neg_neg, stableRoot_zero j.isLt, mul_zero,
          Even.neg_pow (even_two_mul n), he j]
    · have hp' : (p * p.comp (-X)).natDegree ≤ 2*n := by
        apply le_trans natDegree_mul_le
        rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, two_mul]
        exact Nat.add_le_add (polyDenom_degree n) (polyDenom_degree n)
      have hq : q.natDegree ≤ 2*n := by
        apply natDegree_add_le_of_degree_le (by simp)
        exact (natDegree_C_mul_le _ _).trans (by simp)
      apply lt_of_le_of_lt (max_le hp' hq)
      simp [two_mul]
  have hv := congrArg (Polynomial.eval z) hp
  simpa only [p, q, eval_mul, eval_comp, eval_neg, eval_X, polyDenom_eval, eval_add,
    eval_one, eval_C, eval_pow] using hv

theorem complexDenom_norm_sq (hn : 0 < n) (v : ℝ) :
    ‖complexDenom n (I*v)‖^2 = 1 + v^(2*n) := by
  have hc : conj (complexDenom n (I*v)) = complexDenom n (-(I*v)) := by
    simp [complexDenom]
  apply Complex.ofReal_injective
  rw [Complex.sq_norm, ← Complex.mul_conj, hc, complexDenom_product hn, mul_pow, pow_mul,
    Complex.I_sq, ← mul_assoc, ← mul_pow]
  simp

theorem complexDenom_norm_ge (hn : 0 < n) (v : ℝ) :
    1 ≤ ‖complexDenom n (I*v)‖ ∧ |v|^n ≤ ‖complexDenom n (I*v)‖ := by
  have he := complexDenom_norm_sq hn v
  rw [show v^(2*n) = (|v|^n)^2 by rw [← pow_mul, mul_comm n 2, Even.pow_abs (even_two_mul n)]] at he
  constructor <;> apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp <;>
    linarith only [he, sq_nonneg (|v|^n)]

#print axioms complexDenom_norm_sq

end KiwiLean.R411
