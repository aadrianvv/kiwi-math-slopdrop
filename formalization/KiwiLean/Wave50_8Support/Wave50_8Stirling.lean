module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

@[expose] public section

open Real
namespace KiwiLean.Wave50_8

theorem factorial_upper_at_positive (m : ℕ) (hm : 0 < m) :
    (m.factorial:ℝ) ≤ exp 1 * √(m:ℝ) * ((m:ℝ)/exp 1)^m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have H := Stirling.stirlingSeq'_antitone (show 0 ≤ k by omega)
  change Stirling.stirlingSeq (k+1) ≤ Stirling.stirlingSeq 1 at H
  rw [Stirling.stirlingSeq_one,Stirling.stirlingSeq] at H
  have Hpos : 0 < √(2*((k+1:ℕ):ℝ))*(((k+1:ℕ):ℝ)/exp 1)^(k+1) := by positivity
  apply (div_le_iff₀ Hpos).mp at H
  convert H using 1
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have he : √(2:ℝ) ≠ 0 := by positivity
  field_simp [he]

theorem factorial_lower_simple (n : ℕ) :
    √(n:ℝ)*((n:ℝ)/exp 1)^n ≤ (n.factorial:ℝ) := by
  apply le_trans _ (Stirling.le_factorial_stirling n)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sqrt_le_sqrt
  have HP : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  nlinarith [mul_nonneg (sub_nonneg.mpr HP) (show (0:ℝ) ≤ n by positivity)]

/-- Checked factorial-ratio bound for the uniform Fomin–Lulov input.
The exponential powers cancel exactly when n=m*d. -/
theorem factorial_ratio_uniform (m d : ℕ) (hm : 0 < m) (hd : 0 < d) :
    (m.factorial:ℝ)*(d:ℝ)^m / (((m*d).factorial:ℝ)^(1/(d:ℝ))) ≤
      exp 1 * ((m*d:ℕ):ℝ)^(1/2:ℝ) * ((m*d:ℕ):ℝ)^(-1/(2*(d:ℝ))) := by
  let n : ℕ := m*d
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hN : 0 < (n:ℝ) := by simpa [n,Nat.cast_mul] using mul_pos hmR hdR
  have hN1 : (m:ℝ) ≤ n := by
    have H : 1 ≤ d := by omega
    have H' : (1:ℝ) ≤ d := by exact_mod_cast H
    simpa [n,Nat.cast_mul] using mul_le_mul_of_nonneg_left H' hmR.le
  let A : ℝ := ((n:ℝ)/exp 1)^m
  have hA : 0 < A := by dsimp [A]; positivity
  have hden : 0 < (n.factorial:ℝ)^(1/(d:ℝ)) := by positivity
  have Hden := rpow_le_rpow (by positivity : 0 ≤ √(n:ℝ)*((n:ℝ)/exp 1)^n)
      (factorial_lower_simple n) (by positivity : 0 ≤ 1/(d:ℝ))
  have HE : (√(n:ℝ)*((n:ℝ)/exp 1)^n)^(1/(d:ℝ)) =
      (n:ℝ)^(1/(2*(d:ℝ)))*A := by
    rw [mul_rpow (by positivity) (by positivity),sqrt_eq_rpow,← rpow_mul hN.le,
      ← rpow_natCast_mul (by positivity : 0 ≤ (n:ℝ)/exp 1)]
    have hnE : (n:ℝ)*(1/(d:ℝ)) = (m:ℝ) := by
      rw [show (n:ℝ) = (m:ℝ)*(d:ℝ) by simp [n,Nat.cast_mul]]
      field_simp [hdR.ne']
    rw [hnE,rpow_natCast]
    congr 2
    ring
  rw [HE] at Hden
  have hNum : (m.factorial:ℝ)*(d:ℝ)^m ≤ exp 1*√(n:ℝ)*A := by
    calc
      _ ≤ (exp 1*√(m:ℝ)*((m:ℝ)/exp 1)^m)*(d:ℝ)^m :=
        mul_le_mul_of_nonneg_right (factorial_upper_at_positive m hm) (by positivity)
      _ = exp 1*√(m:ℝ)*A := by
        rw [mul_assoc,← mul_pow]
        congr 2
        simp only [n,Nat.cast_mul]
        ring
      _ ≤ _ := by
        gcongr
  change _ / (n.factorial:ℝ)^(1/(d:ℝ)) ≤ _
  calc
    _ ≤ (exp 1*√(n:ℝ)*A)/((n:ℝ)^(1/(2*(d:ℝ)))*A) :=
      div_le_div₀ (by positivity) hNum (by positivity) Hden
    _ = _ := by
      change _ = exp 1*(n:ℝ)^(1/2:ℝ)*(n:ℝ)^(-1/(2*(d:ℝ)))
      rw [show -1/(2*(d:ℝ)) = -(1/(2*(d:ℝ))) by ring, rpow_neg hN.le,
        ← sqrt_eq_rpow]
      have hp : (n:ℝ)^(1/(2*(d:ℝ))) ≠ 0 := by positivity
      field_simp [hp,hA.ne']

#print axioms factorial_ratio_uniform
end KiwiLean.Wave50_8
