import KiwiLean.R552.BernoulliMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Basic

/-! # Exact circle coefficients and the uniform Bernoulli arc envelope -/

set_option autoImplicit false

open Set Finset Polynomial intervalIntegral
open scoped BigOperators Classical Topology
noncomputable section
namespace KiwiLean.R552

def unitPhase (θ : ℝ) : ℂ := Complex.exp ((θ:ℂ)*Complex.I)

@[simp] theorem norm_unitPhase (θ : ℝ) : ‖unitPhase θ‖ = 1 := by
  simp [unitPhase,Complex.norm_exp,Complex.mul_re]

def bernoulliCF (s : Multiset ℝ) (θ : ℝ) : ℂ :=
  (bernoulliPGF s).eval₂ Complex.ofRealHom (unitPhase θ)

private theorem bernoulliCF_cons (a : ℝ) (s : Multiset ℝ) (θ : ℝ) :
    bernoulliCF (a ::ₘ s) θ = ((1-a:ℝ)+(a:ℂ)*unitPhase θ)*bernoulliCF s θ := by
  unfold bernoulliCF bernoulliPGF
  simp only [Multiset.map_cons,Multiset.prod_cons,eval₂_mul,eval₂_add,eval₂_C,eval₂_X]
  rfl

theorem normSq_bernoulli_step (p θ : ℝ) :
    Complex.normSq (((1-p:ℝ):ℂ)+(p:ℂ)*unitPhase θ) =
      1-4*p*(1-p)*(Real.sin (θ/2))^2 := by
  have Hc : Real.cos θ = 1-2*(Real.sin (θ/2))^2 := by
    conv_lhs => rw [show θ = 2*(θ/2) by ring,Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq (θ/2)]
  unfold unitPhase
  rw [Complex.exp_mul_I,Complex.normSq_apply]
  rw [← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one]
  calc
    _ = (1-p)^2+2*(1-p)*p*Real.cos θ+p^2*((Real.sin θ)^2+(Real.cos θ)^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,Hc]; ring

theorem norm_bernoulli_step_le (p θ : ℝ) :
    ‖((1-p:ℝ):ℂ)+(p:ℂ)*unitPhase θ‖ ≤ Real.exp (-2*p*(1-p)*(Real.sin (θ/2))^2) := by
  apply le_of_not_gt
  intro hn
  have h := pow_lt_pow_left₀ hn (Real.exp_pos _).le (by norm_num : (2:ℕ) ≠ 0)
  rw [← Real.exp_nat_mul,Complex.sq_norm,normSq_bernoulli_step] at h
  have h' := Real.add_one_le_exp (-4*p*(1-p)*(Real.sin (θ/2))^2)
  have he : (2:ℝ)*(-2*p*(1-p)*(Real.sin (θ/2))^2) =
      -4*p*(1-p)*(Real.sin (θ/2))^2 := by ring
  rw [Nat.cast_ofNat,he] at h
  linarith only [h,h']

theorem norm_bernoulliCF_le (s : Multiset ℝ) (θ : ℝ) :
    ‖bernoulliCF s θ‖ ≤ Real.exp (-2*bernoulliVariance s*(Real.sin (θ/2))^2) := by
  induction s using Multiset.induction_on with
  | empty => simp [bernoulliCF,bernoulliPGF,bernoulliVariance]
  | cons a t ih =>
    rw [bernoulliCF_cons,norm_mul]
    refine (mul_le_mul (norm_bernoulli_step_le a θ) ih (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    simp only [bernoulliVariance,Multiset.map_cons,Multiset.sum_cons]
    ring

private theorem abs_sin_half_lower {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    |θ|/Real.pi ≤ |Real.sin (θ/2)| := by
  have h : |θ/2| ≤ Real.pi/2 := by rw [abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]; linarith only [hθ]
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (h.trans (by linarith [Real.pi_pos]))]
  have H := Real.mul_le_sin (abs_nonneg (θ/2)) h
  rw [abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at H
  have HH : 2/Real.pi*(|θ|/2) = |θ|/Real.pi := by ring
  rw [HH] at H
  simpa only [abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] using H

theorem norm_bernoulliCF_gaussian (s : Multiset ℝ) (hV : 0 ≤ bernoulliVariance s)
    {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    ‖bernoulliCF s θ‖ ≤ Real.exp (-(2/Real.pi^2)*bernoulliVariance s*θ^2) := by
  have hSq : (|θ|/Real.pi)^2 ≤ |Real.sin (θ/2)|^2 :=
    pow_le_pow_left₀ (by positivity) (abs_sin_half_lower hθ) 2
  rw [sq_abs,div_pow,sq_abs] at hSq
  refine (norm_bernoulliCF_le s θ).trans (Real.exp_le_exp.mpr ?_)
  have H := mul_le_mul_of_nonneg_left hSq (show 0 ≤ 2*bernoulliVariance s by positivity)
  have he : 2*bernoulliVariance s*(θ^2/Real.pi^2) =
      (2/Real.pi^2)*bernoulliVariance s*θ^2 := by ring
  rw [he] at H
  linarith only [H]

private theorem integral_fourier_frequency (m : ℤ) :
    (∫ θ in -Real.pi..Real.pi, Complex.exp (((m:ℂ)*Complex.I)*(θ:ℂ))) =
      if m=0 then ((2*Real.pi:ℝ):ℂ) else 0 := by
  by_cases hm : m=0
  · subst m
    simp only [Int.cast_zero,zero_mul,Complex.exp_zero,intervalIntegral.integral_const,ite_true]
    rw [Complex.real_smul]
    push_cast
    ring
  · have hC : (m:ℂ)*Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    rw [integral_exp_mul_complex hC]
    have hPos : (m:ℂ)*Complex.I*(Real.pi:ℂ) = ((m:ℂ)*(Real.pi:ℂ))*Complex.I := by ring
    have hNeg : (m:ℂ)*Complex.I*((-Real.pi:ℝ):ℂ) = -((m:ℂ)*(Real.pi:ℂ))*Complex.I := by push_cast; ring
    rw [hPos,hNeg]
    simp only [Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.sin_int_mul_pi,
      neg_zero,zero_mul,add_zero,sub_self,zero_div,hm,ite_false]

theorem coeff_eq_circle_integral (P : ℝ[X]) (k : ℕ) :
    (∫ θ in -Real.pi..Real.pi, P.eval₂ Complex.ofRealHom (unitPhase θ) *
      Complex.exp (-(k:ℂ)*Complex.I*(θ:ℂ))) = ((2*Real.pi:ℝ):ℂ)*(P.coeff k:ℂ) := by
  have hE (θ : ℝ) :
      P.eval₂ Complex.ofRealHom (unitPhase θ) * Complex.exp (-(k:ℂ)*Complex.I*(θ:ℂ)) =
        ∑ j ∈ P.support, (P.coeff j:ℂ)*Complex.exp (((j:ℂ)-(k:ℂ))*Complex.I*(θ:ℂ)) := by
    conv_lhs => rw [← P.sum_monomial_eq]
    simp only [Polynomial.sum_def,eval₂_finsetSum,eval₂_monomial,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [unitPhase,← Complex.exp_nat_mul,mul_assoc,← Complex.exp_add]
    congr 2
    ring
  simp_rw [hE]
  rw [intervalIntegral.integral_finsetSum]
  · have HI (j : ℕ) : (∫ θ in -Real.pi..Real.pi,
        Complex.exp (((j:ℂ)-(k:ℂ))*Complex.I*(θ:ℂ))) =
          if j=k then ((2*Real.pi:ℝ):ℂ) else 0 := by
      simpa only [Int.cast_sub,Int.cast_natCast,sub_eq_zero,Int.natCast_inj] using
        integral_fourier_frequency ((j:ℤ)-(k:ℤ))
    simp only [intervalIntegral.integral_const_mul,HI,mul_ite,mul_zero]
    rw [Finset.sum_ite_eq']
    by_cases hk : k ∈ P.support
    · simp [hk,mul_comm]
    · have h : P.coeff k = 0 := notMem_support_iff.mp hk
      simp [hk,h]
  · intro j hj
    exact (by fun_prop : Continuous (fun θ : ℝ =>
      (P.coeff j:ℂ)*Complex.exp (((j:ℂ)-(k:ℂ))*Complex.I*(θ:ℂ)))).intervalIntegrable _ _

#print axioms norm_bernoulliCF_gaussian
#print axioms coeff_eq_circle_integral

end KiwiLean.R552
