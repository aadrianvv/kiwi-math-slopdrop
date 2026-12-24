import KiwiLean.R411.PolynomialCap

/-! # Stationary comparison using the zeros of Tₙ

At those n points, the absolute derivative of Tₙ is at least n and
alternates in sign. This allows comparison with a competitor whose
amplitude exceeds one when its highest derivative cap has been reduced.
-/
noncomputable section
namespace KiwiLean.R411.Alternation
open Real Set Polynomial Polynomial.Chebyshev
open Spline (sigma)
variable {n k i : ℕ} {a c r τ x : ℝ} {F : ℝ → ℝ}

def rootAngle (n i : ℕ) := ((i:ℝ)*π+π/2)/n

theorem root_angle (hi : i < n) : rootAngle n i ∈ Ioo (0:ℝ) π := by
  have hn : 0 < n := by omega
  refine ⟨by unfold rootAngle; positivity,?_⟩
  rw [rootAngle,div_lt_iff₀ (by positivity)]
  have hi' : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_right hi' pi_pos.le,pi_pos]

theorem root_slope (hi : i < n) (he : a = rootAngle n i) :
    (T ℝ n).eval (-Real.cos a) = 0 ∧
    (n:ℝ) ≤ (-1:ℝ)^n * (-1:ℝ)^i * (-(derivative (T ℝ n)).eval (-Real.cos a)) := by
  have hn : 0 < n := by omega
  have hs : 0 < Real.sin a := by
    rw [he]
    exact sin_pos_of_pos_of_lt_pi (root_angle hi).1 (root_angle hi).2
  have ha : n*a = i*π+π/2 := by rw [he,rootAngle,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  constructor
  · rw [T_eval_neg,T_real_cos,Int.cast_natCast,ha,cos_add_pi_div_two,sin_nat_mul_pi,neg_zero,mul_zero]
  have hd := ((T ℝ n).hasDerivAt (Real.cos a)).comp a (Real.hasDerivAt_cos a)
  change HasDerivAt (fun x => (T ℝ n).eval (Real.cos x))
    ((derivative (T ℝ n)).eval (Real.cos a) * -Real.sin a) a at hd
  have he' : (fun x => (T ℝ n).eval (Real.cos x)) = (fun x => Real.cos (n*x)) := by
    funext x
    rw [T_real_cos,Int.cast_natCast]
  rw [he'] at hd
  have hh := hd.unique ((hasDerivAt_id' a).const_mul (n:ℝ)).cos
  rw [ha,sin_add_pi_div_two,cos_nat_mul_pi,mul_one] at hh
  rw [derivative_reflect,neg_mul,neg_neg]
  have h1 : (-1:ℝ)^n*(-1)^n = 1 := by rw [←sq,←sq_abs,abs_pow,abs_neg,abs_one,one_pow,one_pow]
  have h2 : (-1:ℝ)^i*(-1)^i = 1 := by rw [←sq,←sq_abs,abs_pow,abs_neg,abs_one,one_pow,one_pow]
  apply le_of_mul_le_mul_right _ hs
  refine (mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) (sin_le_one a)).trans_eq ?_
  linear_combination (-1:ℝ)^i * hh -
    ((-1:ℝ)^i * (derivative (T ℝ n)).eval (Real.cos a)*Real.sin a)*h1 - (n:ℝ)*h2

theorem root_samples (hf : JetClass n τ (-1) 1 F) (hr : |r| < c*n) :
    Samples (perturb n F r (-c)) n := by
  let y (i : ℕ) := -Real.cos (rootAngle n i)
  have hy (i : ℕ) : y i ∈ Icc (-1:ℝ) 1 := by
    unfold y
    exact ⟨neg_le_neg (cos_le_one _),neg_le.mp (by linarith [neg_one_le_cos (rootAngle n i)])⟩
  refine ⟨(-1:ℝ)^n,y,fun i _ => hy i,?_,?_⟩
  · intro i hi
    have hn : 0 < n := by omega
    apply neg_lt_neg
    refine strictAntiOn_cos (Ioo_subset_Icc_self (root_angle (by omega : i < n)))
      (Ioo_subset_Icc_self (root_angle hi)) ?_
    unfold rootAngle
    gcongr
    exact_mod_cast Nat.lt_succ_self i
  intro i hi
  have hc : 0 < c := pos_of_mul_pos_left ((abs_nonneg _).trans_lt hr) (Nat.cast_nonneg _)
  let s := (-1:ℝ)^n*(-1)^i
  have hs : |s| = 1 := by simp [s,abs_mul]
  have he := root_slope hi rfl
  change (T ℝ n).eval (y i) = 0 ∧ (n:ℝ) ≤ s*(-(derivative (T ℝ n)).eval (y i)) at he
  have hh : s*(r*F (y i)) < c*n := by
    refine lt_of_le_of_lt (le_abs_self _) ?_
    rw [abs_mul,hs,one_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf.2.1 _ (hy _))).trans_lt hr
  change 0 < s*((T ℝ n).eval (y i) + -c*(derivative (T ℝ n)).eval (y i) - r*F (y i))
  rw [he.1]
  linarith only [hh,mul_le_mul_of_nonneg_left he.2 hc.le]

theorem top_comparison (hn : 0 < n) (hf : JetClass n τ (-1) 1 F) (ht : τ ≤ sigma n)
    (hr : |r| * τ ≤ sigma n) (c : ℝ) :
    MonotoneOn (iteratedDeriv (n-1) (perturb n F r c)) (Icc (-1) 1) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with he|h
  · exact he ▸ le_rfl
  have hh := hf.2.2 b hb a ha
  rw [abs_of_pos (sub_pos.mpr h)] at hh
  have he : r * (iteratedDeriv (n-1) F b - iteratedDeriv (n-1) F a) ≤ sigma n*(b-a) := le_trans (le_abs_self (r * (iteratedDeriv (n-1) F b - iteratedDeriv (n-1) F a)))
    ((abs_mul _ _).le.trans ((mul_le_mul_of_nonneg_left hh (abs_nonneg r)).trans
      (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr h.le))))
  rw [jet (hf.mono ht) (by omega) r c a,jet (hf.mono ht) (by omega) r c b,
    Nat.sub_add_cancel hn,top hn,top hn]
  linarith only [top_slope hn h,he]

#print axioms root_samples
end KiwiLean.R411.Alternation
