import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss

/-! # A modest polynomial derivative bound for the transfer arc

Chebyshev orthogonality bounds each coefficient by twice the sup norm.
The derivative of the j-th Chebyshev polynomial has sup norm at most
j². The resulting O(N³) bound suffices for LINEAR's logarithmic cutoff.
-/

set_option autoImplicit false

open Set Finset Filter Polynomial Polynomial.Chebyshev MeasureTheory intervalIntegral
open scoped BigOperators Classical Topology
noncomputable section
namespace KiwiLean.R552

private theorem abs_eval_chebT_le (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    |(T ℝ n).eval x| ≤ 1 := by
  rw [← Real.cos_arccos hx.1 hx.2,T_real_cos]
  exact Real.abs_cos_le_one _

private theorem abs_eval_chebU_le (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    |(U ℝ n).eval x| ≤ (n:ℝ)+1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one,U_one,eval_mul,eval_ofNat,eval_X,abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h : |x| ≤ 1 := abs_le.mpr ⟨hx.1,hx.2⟩
    linarith only [h]
  | more n hn _ =>
    have H := U_eq_two_mul_T_add_U ℝ (n:ℤ)
    rw [show ((n+2:ℕ):ℤ)=(n:ℤ)+2 by omega,H,eval_add,eval_mul,eval_ofNat]
    have hT := abs_eval_chebT_le (n+2) hx
    have h := abs_add_le (2*(T ℝ ((n+2:ℕ):ℤ)).eval x) ((U ℝ n).eval x)
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
    push_cast at h hT ⊢
    linarith only [h,hT,hn]

theorem abs_eval_derivative_chebT_le (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    |(T ℝ n).derivative.eval x| ≤ (n:ℝ)^2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [T_derivative_eq_U,eval_mul,eval_intCast,Int.cast_natCast,
      show ((n+1:ℕ):ℤ)-1=(n:ℤ) by omega,
      abs_mul,abs_of_nonneg (Nat.cast_nonneg _),pow_two,Nat.cast_succ]
    exact mul_le_mul_of_nonneg_left (abs_eval_chebU_le n hx) (by positivity)

private theorem cheb_coefficients {P : ℝ[X]} {N : ℕ} (hN : P.natDegree ≤ N) :
    ∃ c : ℕ → ℝ, P = ∑ n ∈ Finset.range (N+1), c n • T ℝ n := by
  have hd : P.degree ≤ N := degree_le_of_natDegree_le hN
  have hmem : P ∈ degreeLT ℝ (N+1) := by
    rw [mem_degreeLT]
    exact hd.trans_lt (by exact_mod_cast Nat.lt_succ_self N)
  rw [← Sequence.span_degreeLT (chebyshevTSequence ℝ) (by simp),
    show Set.Iio (N+1) = Finset.range (N+1) by simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  simpa only [chebyshevTSequence,eq_comm] using hmem

private theorem cheb_coeff_orthogonal {P : ℝ[X]} {N : ℕ} (c : ℕ → ℝ)
    (hP : P = ∑ n ∈ Finset.range (N+1), c n • T ℝ n) {j : ℕ} (hj : j ≤ N) :
    (∫ x, P.eval x*(T ℝ j).eval x ∂measureT) =
      c j * (∫ x, (T ℝ j).eval x*(T ℝ j).eval x ∂measureT) := by
  rw [hP]
  simp only [eval_finsetSum,eval_smul,smul_eq_mul,Finset.sum_mul,mul_assoc]
  rw [MeasureTheory.integral_finsetSum]
  · simp only [MeasureTheory.integral_const_mul]
    apply Finset.sum_eq_single j
    · intro i hi hne
      rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne hne,mul_zero]
    · exact fun H => (H (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim
  · intro j hj
    exact integrable_measureT (by fun_prop)

private theorem cheb_coeff_bound {P : ℝ[X]} {N : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ x ∈ Icc (-1:ℝ) 1, |P.eval x| ≤ B) (c : ℕ → ℝ)
    (hP : P = ∑ n ∈ Finset.range (N+1), c n • T ℝ n) {j : ℕ} (hj : j ≤ N) :
    |c j| ≤ 2*B := by
  have H := cheb_coeff_orthogonal c hP hj
  have hNorm : |∫ x, P.eval x*(T ℝ j).eval x ∂measureT| ≤ B*Real.pi := by
    rw [integral_measureT_eq_integral_cos,← Real.norm_eq_abs]
    have H₀ := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := Real.pi) (C := B)
      (f := fun t => P.eval (Real.cos t)*(T ℝ j).eval (Real.cos t)) (by
        intro t ht
        rw [Real.norm_eq_abs,abs_mul]
        have htseg : Real.cos t ∈ Icc (-1:ℝ) 1 := ⟨Real.neg_one_le_cos t,Real.cos_le_one t⟩
        calc
          _ ≤ B*1 := mul_le_mul (hBound _ htseg) (abs_eval_chebT_le j htseg) (abs_nonneg _) hB
          _ = _ := mul_one _)
    simpa only [sub_zero, abs_of_nonneg Real.pi_pos.le] using H₀
  rw [H,abs_mul] at hNorm
  by_cases h : j=0
  · subst j
    rw [Int.natCast_zero,integral_eval_T_real_mul_self_measureT_zero,abs_of_nonneg Real.pi_pos.le] at hNorm
    have H := le_of_mul_le_mul_right hNorm Real.pi_pos
    linarith only [H,hB]
  · rw [integral_T_real_mul_self_measureT_of_ne_zero h,abs_of_nonneg (by positivity : 0 ≤ Real.pi/2)] at hNorm
    apply le_of_mul_le_mul_right _ Real.pi_pos
    linarith only [hNorm]

/-- An elementary Markov-type bound with a cubic degree factor. -/
theorem polynomial_derivative_bound_unit {P : ℝ[X]} {N : ℕ} {B : ℝ} (hN : P.natDegree ≤ N)
    (hB : 0 ≤ B) (hBound : ∀ x ∈ Icc (-1:ℝ) 1, |P.eval x| ≤ B)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    |P.derivative.eval x| ≤ 2*B*((N:ℝ)+1)^3 := by
  obtain ⟨c,hc⟩ := cheb_coefficients hN
  have Hb (i : ℕ) (hi : i ∈ Finset.range (N+1)) : |c i| ≤ 2*B :=
    cheb_coeff_bound hB hBound c hc (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [hc,derivative_sum,eval_finsetSum]
  calc
    _ ≤ ∑ j ∈ Finset.range (N+1), |((c j • T ℝ j).derivative).eval x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (N+1), (2*B)*((N:ℝ)+1)^2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [derivative_smul,eval_smul,smul_eq_mul,abs_mul]
      have hJ : (j:ℝ) ≤ N+1 := by exact_mod_cast (Finset.mem_range.mp hj).le
      exact mul_le_mul (Hb j hj)
        ((abs_eval_derivative_chebT_le j hx).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 2))
        (abs_nonneg _) (by positivity)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one]; ring

#print axioms polynomial_derivative_bound_unit

end KiwiLean.R552
