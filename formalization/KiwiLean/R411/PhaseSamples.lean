import KiwiLean.R411.RootSamples

/-! # Alternation a quarter-period from each Chebyshev extremum -/
noncomputable section
namespace KiwiLean.R411.Alternation
open Real Set Polynomial Polynomial.Chebyshev
open Spline (sigma)
variable {n k i : ℕ} {a c r τ x : ℝ} {F : ℝ → ℝ}

def phaseAngle (n i : ℕ) := ((i:ℝ)*π+π/4)/n

theorem phase_angle (hi : i < n) : phaseAngle n i ∈ Ioo (0:ℝ) π := by
  have hn : 0 < n := by omega
  refine ⟨by unfold phaseAngle; positivity,?_⟩
  rw [phaseAngle,div_lt_iff₀ (by positivity)]
  have hi' : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_right hi' pi_pos.le,pi_pos]

theorem phase_slope (hi : i < n) (he : a = phaseAngle n i) :
    0.7 ≤ (-1:ℝ)^n * (-1:ℝ)^i * (T ℝ n).eval (-Real.cos a) ∧
    0.7*n ≤ (-1:ℝ)^n * (-1:ℝ)^i * (-(derivative (T ℝ n)).eval (-Real.cos a)) := by
  have hn : 0 < n := by omega
  have hs : 0 < Real.sin a := by
    rw [he]
    exact sin_pos_of_pos_of_lt_pi (phase_angle hi).1 (phase_angle hi).2
  have ha : n*a = i*π+π/4 := by rw [he,phaseAngle,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  have h1 : (-1:ℝ)^n*(-1)^n = 1 := by rw [←sq,←sq_abs,abs_pow,abs_neg,abs_one,one_pow,one_pow]
  have h2 : (-1:ℝ)^i*(-1)^i = 1 := by rw [←sq,←sq_abs,abs_pow,abs_neg,abs_one,one_pow,one_pow]
  have h3 : 0.7 ≤ √2/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  constructor
  · rw [T_eval_neg,Int.cast_negOnePow_natCast,T_real_cos,Int.cast_natCast,ha,Real.cos_add,cos_pi_div_four,
      sin_nat_mul_pi,cos_nat_mul_pi,zero_mul,sub_zero,←mul_assoc ((-1:ℝ)^n) ((-1:ℝ)^i),←mul_assoc,mul_mul_mul_comm,h1,h2,one_mul,one_mul]
    exact h3
  have hd := ((T ℝ n).hasDerivAt (Real.cos a)).comp a (Real.hasDerivAt_cos a)
  change HasDerivAt (fun x => (T ℝ n).eval (Real.cos x))
    ((derivative (T ℝ n)).eval (Real.cos a) * -Real.sin a) a at hd
  have he' : (fun x => (T ℝ n).eval (Real.cos x)) = (fun x => Real.cos (n*x)) := by
    funext x
    rw [T_real_cos,Int.cast_natCast]
  rw [he'] at hd
  have hh := hd.unique ((hasDerivAt_id' a).const_mul (n:ℝ)).cos
  rw [ha,Real.sin_add,sin_nat_mul_pi,cos_nat_mul_pi,sin_pi_div_four,zero_mul,zero_add,mul_one] at hh
  rw [derivative_reflect,neg_mul,neg_neg]
  apply le_of_mul_le_mul_right _ hs
  refine (mul_le_of_le_one_right (by positivity) (sin_le_one a)).trans
    ((mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg n)).trans_eq ?_)
  linear_combination (-1:ℝ)^i * hh -
    ((-1:ℝ)^i * (derivative (T ℝ n)).eval (Real.cos a)*Real.sin a)*h1 - (n:ℝ)*(√2/2)*h2

theorem phase_samples (hf : JetClass n τ (-1) 1 F) (hc : 0 ≤ c) (hr : |r| < 0.7*(1+c*n)) :
    Samples (perturb n F r (-c)) n := by
  let y (i : ℕ) := -Real.cos (phaseAngle n i)
  have hy (i : ℕ) : y i ∈ Icc (-1:ℝ) 1 := by
    unfold y
    exact ⟨neg_le_neg (cos_le_one _),neg_le.mp (by linarith [neg_one_le_cos (phaseAngle n i)])⟩
  refine ⟨(-1:ℝ)^n,y,fun i _ => hy i,?_,?_⟩
  · intro i hi
    have hn : 0 < n := by omega
    apply neg_lt_neg
    refine strictAntiOn_cos (Ioo_subset_Icc_self (phase_angle (by omega : i < n)))
      (Ioo_subset_Icc_self (phase_angle hi)) ?_
    unfold phaseAngle
    gcongr
    exact_mod_cast Nat.lt_succ_self i
  intro i hi
  let s := (-1:ℝ)^n*(-1)^i
  have hs : |s| = 1 := by simp [s,abs_mul]
  have he := phase_slope hi rfl
  change 0.7 ≤ s*(T ℝ n).eval (y i) ∧ 0.7*n ≤ s*(-(derivative (T ℝ n)).eval (y i)) at he
  have hh : s*(r*F (y i)) < 0.7*(1+c*n) := by
    refine lt_of_le_of_lt (le_abs_self _) ?_
    rw [abs_mul,hs,one_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf.2.1 _ (hy _))).trans_lt hr
  change 0 < s*((T ℝ n).eval (y i) + -c*(derivative (T ℝ n)).eval (y i) - r*F (y i))
  linarith only [hh,he.1,mul_le_mul_of_nonneg_left he.2 hc]


#print axioms phase_samples
end KiwiLean.R411.Alternation
