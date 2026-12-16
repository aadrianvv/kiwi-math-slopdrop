import KiwiLean.R398.RadialEndpoint

/-!
# Exact radial endpoint: Euler's limit and reflection

Pair each linear factor at the reflected Gamma arguments. The products
are exactly the factors from the contiguous relation. Reflection then
turns the quotient into 2 cos(π √(1/9-4s/3)), giving (11).
-/

namespace KiwiLean.R398.Arm.Transform.Radial

open KiwiLean.R404.Triangular Complex Set Filter Finset
open scoped Real Topology
noncomputable section

def gammaArg (s : ℂ) : ℂ := 1/2 - (radicand s).sqrt

def pairSeq (s : ℂ) (n : ℕ) :=
  GammaSeq (gammaArg s) n * GammaSeq (1-gammaArg s) n

theorem factor_split (s : ℂ) (j : ℕ) :
    (gammaArg s + j) * (1 - gammaArg s + j) = factor s j := by
  unfold gammaArg factor lower
  have sq := root_sq (radicand s)
  unfold radicand at *
  push_cast at *
  linear_combination -sq

theorem factor_ne {s : ℂ} (lo : 0 ≤ s.re) (j : ℕ) : factor s j ≠ 0 := by
  have a : 0 < lower j := lower_pos j
  have b : 0 < lower j - 2/3 := by unfold lower;linarith [Nat.cast_nonneg (α := ℝ) j]
  have pos : 0 < (factor s j).re := by
    rw [factor,show (2/3:ℂ) = ((2/3:ℝ):ℂ) by norm_num,
      show (4/3:ℂ) = ((4/3:ℝ):ℂ) by norm_num]
    simp only [add_re,mul_re,sub_re,sub_im,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact add_pos_of_pos_of_nonneg (mul_pos a b) (mul_nonneg (by norm_num) lo)
  exact fun h => pos.ne' (by rw [h,zero_re])

theorem pair_eq (s : ℂ) (n : ℕ) (nz : n ≠ 0) :
    pairSeq s n = (n:ℂ) * (n.factorial:ℂ)^2 / ∏ j ∈ range (n+1), factor s j := by
  have pow : (n:ℂ)^gammaArg s * (n:ℂ)^(1-gammaArg s) = n := by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr nz),add_sub_cancel,cpow_one]
  rw [pairSeq,GammaSeq,GammaSeq,div_mul_div_comm,← prod_mul_distrib]
  simp_rw [factor_split]
  rw [mul_mul_mul_comm,pow,pow_two]

theorem pair_endpoint {s : ℂ} (lo : 0 ≤ s.re) (n : ℕ) (nz : n ≠ 0) :
    pairSeq s n * endpoint s 0 = pairSeq 0 n * endpoint s (n+1) := by
  have nz₁ : ∏ j ∈ range (n+1), factor s j ≠ 0 := prod_ne_zero_iff.mpr fun j _ => factor_ne lo j
  have nz₂ : ∏ j ∈ range (n+1), factor 0 j ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => factor_ne (by simp) j
  rw [pair_eq s n nz,pair_eq 0 n nz,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_eq_div_iff nz₁ nz₂).mpr
  linear_combination ((n:ℂ) * (n.factorial:ℂ)^2) * endpoint_prod s (n+1)

theorem pair_limit (s : ℂ) :
    Tendsto (pairSeq s) atTop (𝓝 ((π:ℂ) / branch (radicand s))) := by
  have t := (GammaSeq_tendsto_Gamma (gammaArg s)).mul (GammaSeq_tendsto_Gamma (1-gammaArg s))
  have eq : (π:ℂ)*gammaArg s = π/2 - π * (radicand s).sqrt := by unfold gammaArg;ring
  rw [Gamma_mul_Gamma_one_sub,eq,Complex.sin_pi_div_two_sub] at t
  exact t

theorem branch_zero : branch (radicand 0) = 1/2 := by
  have sq : (radicand 0).sqrt ^ 2 = (1/3 : ℂ)^2 := by
    rw [root_sq,radicand]
    push_cast
    ring
  have e : (π:ℂ) * (1/3) = π/3 := by ring
  have hcos : Complex.cos ((π:ℂ)/3) = 1/2 := by
    have h := congrArg Complex.ofReal Real.cos_pi_div_three
    rw [ofReal_cos] at h
    push_cast at h
    exact h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · rw [branch,h,e,hcos]
  · rw [branch,h,mul_neg,cos_neg,e,hcos]

theorem denom_ne {s : ℂ} (lo : 0 ≤ s.re) : denom s ≠ 0 := by
  intro eq
  have e := denom_zero (by linarith : -1 ≤ s.re) eq
  rw [e,pole_re] at lo
  norm_num at lo

theorem endpoint_value {s : ℂ} (lo : 0 ≤ s.re) : endpoint s 0 = denom s := by
  have a := (pair_limit s).mul_const (endpoint s 0)
  have b := (pair_limit 0).mul ((tendsto_add_atTop_iff_nat 1).mpr (endpoint_limit s))
  have p := tendsto_nhds_unique a (b.congr' (by
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n nz
    exact (pair_endpoint lo n nz).symm))
  rw [branch_zero,mul_one] at p
  have ne : branch (radicand s) ≠ 0 := (mul_ne_zero_iff.mp (denom_ne lo)).2
  have pn : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [denom]
  field_simp at p
  rw [p,mul_comm]

end
end KiwiLean.R398.Arm.Transform.Radial
