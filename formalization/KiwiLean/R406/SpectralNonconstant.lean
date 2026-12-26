import KiwiLean.R406.SpectralData

/-! The transfer coefficient cannot be constant. Differentiating at
zero and using the first positive spectral zero suffices even for a
nonzero phase twist. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace SpectralData
variable {a δ : ℝ} {f C : ℂ → ℂ} (S : SpectralData a δ f C)
include S

lemma prod : ∃ E, PositiveProduct f E := by
  obtain ⟨E,p,m,s,h⟩ := positive_genus_zero S.entire S.positive S.many S.growth
  exact ⟨E,p,m,s,h⟩

lemma slope_pos {E : ℕ → ℝ} (P : PositiveProduct f E) (x : ℝ) (xp : 0 < x) :
    (E 0)⁻¹ ≤ ‖_root_.slope f 0 (-(x:ℂ))‖ := by
  have B : 1 + x/E 0 ≤ ‖f (-(x:ℂ)) / f 0‖ := by
    apply ge_of_tendsto (P.prod _).norm
    filter_upwards [eventually_ge_atTop ({0}:Finset ℕ)] with s hs
    have H (i : ℕ) : ‖1 - (-(x:ℂ))/(E i:ℂ)‖ = 1 + x/E i := by
      have ep := P.pos i
      rw [neg_div,sub_neg_eq_add,←Complex.ofReal_div,←Complex.ofReal_one,←Complex.ofReal_add,
        Complex.norm_real,norm_eq_abs,abs_of_nonneg (by positivity)]
    simp only [H]
    have K (i : ℕ) : 1 ≤ 1 + x/E i :=
      le_add_of_nonneg_right (div_nonneg xp.le (P.pos i).le)
    simpa using Finset.prod_le_prod_of_subset_of_one_le₀ (f := fun i => 1+x/E i)
      hs (fun i _ => zero_le_one.trans (K i)) (fun i _ _ => K i)
  rw [S.origin,div_one,div_eq_mul_inv] at B
  rw [slope_def_field,sub_zero,norm_div,norm_neg,Complex.norm_real,norm_eq_abs,abs_of_pos xp,
    le_div_iff₀ xp]
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [S.origin,norm_one]
  linarith

lemma derivative_ne : deriv f 0 ≠ 0 := by
  obtain ⟨E,P⟩ := S.prod
  intro e
  have D := (S.entire 0).hasDerivAt
  rw [e,hasDerivAt_iff_tendsto_slope,tendsto_zero_iff_norm_tendsto_zero] at D
  have L : Tendsto (fun x : ℝ => -(x:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [Pi.neg_def] using ((Complex.continuous_ofReal.neg.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))
  have K : (E 0)⁻¹ ≤ 0 := by
    apply ge_of_tendsto (D.comp L)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact S.slope_pos P x hx
  exact (inv_pos.mpr (P.pos 0)).not_ge K

lemma nonconstant (h : ∀ z, C z = C 0) : False := by
  have D (u k : ℂ) : HasDerivAt (fun z => k*f (u*z)) (k*(deriv f 0*u)) 0 := by
    have H : HasDerivAt f (deriv f 0) (u*0) := by rw [mul_zero];exact (S.entire 0).hasDerivAt
    simpa using (H.comp 0 ((hasDerivAt_id' 0).const_mul u)).const_mul k
  have H := (D (rot (2*a)) (rot δ)).add (D (rot (-(2*a))) (rot (-δ)))
  have eq : (fun z => rot δ*f (rot (2*a)*z)) + (fun z => rot (-δ)*f (rot (-(2*a))*z)) =
      fun z => C 0*f z := by funext z;rw [Pi.add_apply,S.equation,h]
  rw [eq] at H
  have K := H.unique ((S.entire 0).hasDerivAt.const_mul (C 0))
  have B : (rot (δ+2*a)+rot (-(δ+2*a))) * deriv f 0 = C 0 * deriv f 0 := by
    rw [neg_add,rot_add,rot_add (-δ),←K]
    ring
  have J := congrArg Complex.re (mul_right_cancel₀ S.derivative_ne B)
  rw [S.initial,Complex.ofReal_re,rot_neg,Complex.add_re,Complex.conj_re,rot,Complex.exp_re,
    Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_im,Complex.ofReal_re,neg_zero,exp_zero,one_mul] at J
  have L : cos (δ+2*a) = cos δ := by linarith
  have P := cos_lt_cos_of_nonneg_of_le_pi S.dp (by linarith [S.dl,pi_pos] : π/2 ≤ π)
    (by linarith [S.dl,pi_pos] : δ < π/2)
  rw [cos_pi_div_two] at P
  rcases le_or_gt (δ+2*a) π with h|h
  · exact (cos_lt_cos_of_nonneg_of_le_pi S.dp h (by linarith [S.ap])).ne L
  have N := cos_nonpos_of_pi_div_two_le_of_le
    (by linarith [pi_pos] : π/2 ≤ δ+2*a) (by linarith [S.al,S.dl,pi_pos])
  linarith

end SpectralData
end KiwiLean.R406
