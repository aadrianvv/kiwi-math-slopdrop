import KiwiLean.R552.MatchingChebyshevBounds
import Mathlib.Algebra.Order.Field.GeomSum

/-! # From a real half-interval bound to a small complex arc

Iterate the real derivative estimate and bound the complex Taylor
series by a geometric series. The cubic degree loss is harmless for
the logarithmic Taylor cutoff.
-/

set_option autoImplicit false

open Set Finset Filter Polynomial
open scoped BigOperators Classical Topology
noncomputable section
namespace KiwiLean.R552

def polynomialArcScale (N : ℕ) : ℝ := 8*((N:ℝ)+1)^3

theorem polynomial_derivative_bound_half {P : ℝ[X]} {N : ℕ} {B : ℝ}
    (hN : P.natDegree ≤ N) (hB : 0 ≤ B)
    (hBound : ∀ x ∈ Icc (-(1/2):ℝ) 0, |P.eval x| ≤ B)
    {x : ℝ} (hx : x ∈ Icc (-(1/2):ℝ) 0) :
    |P.derivative.eval x| ≤ B*polynomialArcScale N := by
  let A : ℝ[X] := C (1/4)*X-C (1/4)
  have hA (y : ℝ) : A.eval y = y/4-1/4 := by
    simp only [A,eval_sub,eval_mul,eval_C,eval_X]
    ring
  have hAdeg : A.natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact natDegree_mul_le.trans (by simp)
  have hN' : (P.comp A).natDegree ≤ N := natDegree_comp_le.trans (by
    exact (Nat.mul_le_mul hN hAdeg).trans_eq (Nat.mul_one N))
  have hBound' (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) :
      |(P.comp A).eval y| ≤ B := by
    rw [eval_comp,hA]
    apply hBound
    exact ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have H := polynomial_derivative_bound_unit hN' hB hBound'
    (x := 4*x+1) ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have h' : A.derivative = C (1/4) := by simp [A]
  rw [derivative_comp,eval_mul,eval_comp,h',eval_C,hA,
    show (4*x+1)/4-1/4=x by ring,
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)] at H
  dsimp [polynomialArcScale]
  linarith only [H]

theorem polynomial_coeff_bound_half {P : ℝ[X]} {N : ℕ} {B : ℝ}
    (hN : P.natDegree ≤ N) (hB : 0 ≤ B)
    (hBound : ∀ x ∈ Icc (-(1/2):ℝ) 0, |P.eval x| ≤ B) (j : ℕ) :
    |P.coeff j| ≤ B*(polynomialArcScale N)^j := by
  let K := polynomialArcScale N
  have hK : 0 ≤ K := by dsimp [K,polynomialArcScale]; positivity
  have H (j : ℕ) : ((derivative^[j]) P).natDegree ≤ N ∧
      ∀ x ∈ Icc (-(1/2):ℝ) 0, |((derivative^[j]) P).eval x| ≤ B*K^j := by
    induction j with
    | zero => simpa only [Function.iterate_zero, id_eq, pow_zero,mul_one] using And.intro hN hBound
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(natDegree_derivative_le _).trans (Nat.sub_le _ _) |>.trans ih.1,?_⟩
      intro x hx
      rw [pow_succ,← mul_assoc]
      exact polynomial_derivative_bound_half ih.1 (by positivity) ih.2 hx
  have hV := (H j).2 0 (by norm_num)
  rw [← coeff_zero_eq_eval_zero,coeff_iterate_derivative,zero_add,Nat.descFactorial_self,nsmul_eq_mul,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hV
  calc
    |P.coeff j| = 1*|P.coeff j| := (one_mul _).symm
    _ ≤ (j.factorial:ℝ)*|P.coeff j| :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_pos j) (abs_nonneg _)
    _ ≤ B*K^j := by simpa only [mul_comm] using hV

private theorem geomSum_le_two {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2) (N : ℕ) :
    ∑ j ∈ Finset.range N, r^j ≤ 2 := by
  apply le_of_mul_le_mul_right _ (by linarith only [hr'] : 0 < 1-r)
  rw [geom_sum_mul_neg]
  have H : 0 ≤ r^N := by positivity
  linarith only [H,hr']

theorem polynomial_arc_difference {P : ℝ[X]} {N : ℕ} {B : ℝ}
    (hN : P.natDegree ≤ N) (hB : 0 ≤ B)
    (hBound : ∀ x ∈ Icc (-(1/2):ℝ) 0, |P.eval x| ≤ B)
    {z : ℂ} (hz : polynomialArcScale N*‖z‖ ≤ 1/2) :
    ‖P.eval₂ Complex.ofRealHom z-P.eval₂ Complex.ofRealHom 0‖ ≤
      2*B*polynomialArcScale N*‖z‖ := by
  let K := polynomialArcScale N
  let r := K*‖z‖
  have hK : 0 ≤ K := by dsimp [K,polynomialArcScale]; positivity
  have hr : 0 ≤ r := by positivity
  have H : P.eval₂ Complex.ofRealHom z-P.eval₂ Complex.ofRealHom 0 =
      ∑ j ∈ Finset.range N, ((P.coeff (j+1):ℝ):ℂ)*z^(j+1) := by
    have H₀ := P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hN)
    conv_lhs => congr; rw [H₀]
    simp only [eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_X,eval₂_pow]
    rw [Finset.sum_range_succ',eval₂_at_zero]
    simp only [pow_zero,mul_one]
    change (∑ j ∈ Finset.range N, (↑(P.coeff (j+1)):ℂ)*z^(j+1))+(↑(P.coeff 0):ℂ)-
      (↑(P.coeff 0):ℂ)=_ 
    exact add_sub_cancel_right _ _
  rw [H]
  calc
    _ ≤ ∑ j ∈ Finset.range N, ‖((P.coeff (j+1):ℝ):ℂ)*z^(j+1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range N, (B*r)*r^j := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
      calc
        _ ≤ (B*K^(j+1))*‖z‖^(j+1) :=
          mul_le_mul_of_nonneg_right (polynomial_coeff_bound_half hN hB hBound (j+1)) (by positivity)
        _ = _ := by rw [mul_assoc,← mul_pow,pow_succ]; dsimp only [r]; ring
    _ = (B*r)*(∑ j ∈ Finset.range N, r^j) := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      calc
        _ ≤ (B*r)*2 := mul_le_mul_of_nonneg_left (geomSum_le_two hr hz N) (by positivity)
        _ = _ := by dsimp only [r,K]; ring

#print axioms polynomial_arc_difference
end KiwiLean.R552

