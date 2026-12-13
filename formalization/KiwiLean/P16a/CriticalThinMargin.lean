module

public import KiwiLean.P16a.ProfileCore

/-! Margins for direct thinning at the square-root logarithmic scale. -/
@[expose] public section
namespace KiwiLean.P16a.CriticalThin
open Finset Real

variable {L J U b ℓ x y X Y F : ℝ}

structure Scale (L J U b ℓ : ℝ) : Prop where
  large : 1024 ≤ L
  log : J = Real.log L
  j : 2 ≤ J
  u : 0 ≤ U
  len : 100 ≤ ℓ
  cutoff : 1 ≤ b
  small : b ≤ L/(100*ℓ)^2
  margin : (1+100/ℓ)*(U+100*J) ≤ 2*√(L*b)

namespace Scale
variable (h : Scale L J U b ℓ)
include h

lemma pos : 0 < L := by linarith only [h.large]
lemma bl : 0 < b := by linarith only [h.cutoff]
lemma ell : 0 < ℓ := by linarith only [h.len]

lemma root_lower : 100*ℓ*b ≤ √(L*b) := by
  have he := h.ell
  have hb := h.bl
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_pos h.pos hb).le]
  have hs := (le_div_iff₀ (by positivity)).mp h.small
  linarith only [mul_le_mul_of_nonneg_right hs hb.le]

lemma root_upper : 4*√(L*b) ≤ L := by
  have he := h.ell
  have hb := h.bl
  have hl := h.pos
  have hs := (le_div_iff₀ (by positivity)).mp h.small
  have hu : (16:ℝ) ≤ (100*ℓ)^2 := by nlinarith only [h.len]
  apply (sq_le_sq₀ (by positivity) hl.le).mp
  rw [mul_pow,Real.sq_sqrt (mul_pos hl hb).le]
  have h₁ := (mul_le_mul_of_nonneg_left hu hb.le).trans hs
  linarith only [mul_le_mul_of_nonneg_left h₁ hl.le]

lemma u_small : U+100*J ≤ L/2 := by
  have hm := h.margin
  rw [add_mul,one_mul] at hm
  have hp := h.ell
  have hu : 0 ≤ U+100*J := by linarith only [h.j,h.u]
  linarith only [h.root_upper, hm, mul_nonneg (by positivity : 0 ≤ 100/ℓ) hu]

/-- Enough room remains for both the cutoff and a factor exp(Y/ℓ)
in the graph expansion rate. -/
lemma spare :
    ℓ*(U+100*J) + 2*√(L*b) + 3*ℓ*b ≤ 2*ℓ*√(L*b) := by
  have hm := h.margin
  rw [add_mul,one_mul,div_mul_eq_mul_div] at hm
  have hu := (div_le_iff₀ h.ell).mp (show 100*(U+100*J)/ℓ ≤ 2*√(L*b)-(U+100*J) by linarith only [hm])
  rcases le_total (√(L*b)) (U+100*J) with ht | ht
  · linarith only [ht,hu,h.root_lower,Real.sqrt_nonneg (L*b)]
  · linarith only [mul_le_mul_of_nonneg_left ht h.ell.le,h.root_lower,
      mul_le_mul_of_nonneg_right h.len (Real.sqrt_nonneg (L*b)),Real.sqrt_nonneg (L*b)]

/-- Interpolate the arithmetic-geometric mean bound and the bound
obtained by charging half the first two log sizes. -/
lemma cost (hmain : (X+Y)/2+F ≤ L-2*√(L*b)+2*b+1)
    (hsecond : (X+Y)/2+F ≤ L-Y+2) :
    F ≤ L - (X+Y)/2 - U - Y/ℓ - b - 80*J := by
  have he : 0 ≤ ℓ-1 := by linarith only [h.len]
  have hu := mul_le_mul_of_nonneg_left hmain he
  have hj : 0 ≤ ℓ*(J-1) := mul_nonneg h.ell.le (by linarith only [h.j])
  apply (mul_le_mul_iff_right₀ h.ell).mp
  simp only [mul_sub,mul_div_cancel₀ _ h.ell.ne']
  linarith only [h.spare,hu,hsecond,hj,h.len,h.bl]

end Scale

/-- Writing r for two plus the active tail length, the product budget
saves at least L/r. The r cutoff charges then give the square root. -/
lemma arithmetic_bound {t r z : ℝ} (hL : 0 < L) (hb : 0 < b) (hr : 2 ≤ r)
    (ht : t ≤ (r-2)*z) (hu : 2*z+t ≤ L) :
    z + (t - (r-2)*b) ≤ L-2*√(L*b)+2*b := by
  have hr' : 0 < r := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ r-1)
  have he : 2*r*√(L*b) ≤ L + r^2*b := by
    apply (mul_le_mul_iff_right₀ hb).mp
    have hs := sq_nonneg (√(L*b) - r*b)
    rw [sub_sq,Real.sq_sqrt (mul_pos hL hb).le] at hs
    linarith only [hs]
  apply (mul_le_mul_iff_right₀ hr').mp
  linarith only [he,h₁,ht]

end KiwiLean.P16a.CriticalThin
