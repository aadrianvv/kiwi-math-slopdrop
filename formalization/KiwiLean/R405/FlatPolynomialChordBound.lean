import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KiwiLean.R405
open Complex Polynomial
noncomputable section

/-- A degree ≤ 2N honest polynomial has a global Euclidean growth bound in
terms of the physical stereographic denominator. This avoids separate
compactness arguments near ∞ and supplies a uniform lower cone density. -/
theorem flat_polynomial_chord_growth (P:ℂ[X]) {N:ℕ} (hdeg:P.natDegree≤2*N) :
    ∃ C:ℝ,0<C ∧ ∀ z:ℂ,‖P.eval z‖≤C*(1+normSq z)^N := by
  let A := ∑ k ∈ Finset.range (P.natDegree+1),‖P.coeff k‖
  have An : 0≤A := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  let C := (A+1)*2^N
  refine ⟨C,by dsimp [C];positivity,fun z=>?_⟩
  have Z : 1≤1+‖z‖ := by linarith [norm_nonneg z]
  have B : ‖P.eval z‖≤A*(1+‖z‖)^(2*N) := by
    rw [Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    unfold A
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    rw [norm_mul,norm_pow]
    have K : k≤2*N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hdeg
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg z) (by linarith : ‖z‖≤1+‖z‖) k).trans
        (pow_le_pow_right₀ Z K)) (norm_nonneg _)
  have D : (1+‖z‖)^2≤2*(1+normSq z) := by
    rw [← Complex.sq_norm]
    nlinarith [sq_nonneg (‖z‖-1)]
  have H := pow_le_pow_left₀ (sq_nonneg _) D N
  rw [←pow_mul,mul_pow] at H
  calc
    ‖P.eval z‖≤A*(1+‖z‖)^(2*N) := B
    _ ≤ A*(2^N*(1+normSq z)^N) := mul_le_mul_of_nonneg_left H An
    _ ≤ C*(1+normSq z)^N := by
      have hD : 0≤1+normSq z := by linarith [normSq_nonneg z]
      have h := mul_le_mul_of_nonneg_right (show A≤A+1 by linarith)
        (mul_nonneg (pow_nonneg (by norm_num:0≤(2:ℝ)) N) (pow_nonneg hD N))
      dsimp [C]
      simpa only [mul_assoc] using h

/-- The actual flat divisor density dominates the chordal base factor across
the entire finite plane, including points arbitrarily close to ∞. -/
theorem flat_density_dominate_chord (P:ℂ[X]) {N:ℕ} (hn:0<N) (hdeg:P.natDegree≤2*N) :
    ∃ c:ℝ,0<c ∧ ∀ z:ℂ,P.eval z≠0→c/(1+normSq z)≤‖P.eval z‖^(-(1/(N:ℝ))) := by
  obtain ⟨C,cp,H⟩ := flat_polynomial_chord_growth P hdeg
  let p : ℝ := -(1/(N:ℝ))
  have pneg : p≤0 := by dsimp [p]; exact neg_nonpos.mpr (by positivity)
  have npos : 0<(N:ℝ) := by exact_mod_cast hn
  refine ⟨C^p,Real.rpow_pos_of_pos cp _,fun z hz=>?_⟩
  have zpos : 0<‖P.eval z‖ := norm_pos_iff.mpr hz
  have D : 0<1+normSq z := by linarith [normSq_nonneg z]
  have W := Real.rpow_le_rpow_of_nonpos zpos (H z) pneg
  rw [Real.mul_rpow cp.le (pow_nonneg D.le _),←Real.rpow_natCast_mul D.le N p] at W
  have E : (N:ℝ)*p=(-1:ℝ) := by dsimp [p];field_simp [npos.ne']
  rw [E,Real.rpow_neg_one,←div_eq_mul_inv] at W
  exact W

#print axioms flat_polynomial_chord_growth
#print axioms flat_density_dominate_chord
end
end KiwiLean.R405
