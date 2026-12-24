import Mathlib.Analysis.Complex.Basic

/-! The elementary affine map of a rectangle to a half-unit square.
This file is intentionally independent of the percolation library. -/

noncomputable section

open Set Real Complex Function
open scoped Topology

namespace KiwiLean.R404.Triangular

def rectToHalfSquare (a b c d : ℤ) (z : ℝ × ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm
    ((z.1-(a:ℝ))/((b:ℝ)-(a:ℝ))-1/2,(z.2-(c:ℝ))/((d:ℝ)-(c:ℝ))-1/2)

theorem rectToHalfSquare_continuous (a b c d : ℤ) :
    Continuous (rectToHalfSquare a b c d) := by
  let f (z : ℝ × ℝ) := (z.1-(a:ℝ))/((b:ℝ)-(a:ℝ))-1/2
  let g (z : ℝ × ℝ) := (z.2-(c:ℝ))/((d:ℝ)-(c:ℝ))-1/2
  have hf : Continuous f :=
    (((continuous_fst.sub continuous_const).div_const _).sub continuous_const)
  have hg : Continuous g :=
    (((continuous_snd.sub continuous_const).div_const _).sub continuous_const)
  exact Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

#print axioms rectToHalfSquare_continuous

theorem rectToHalfSquare_re (a b c d : ℤ) (z : ℝ × ℝ) :
    (rectToHalfSquare a b c d z).re = (z.1-(a:ℝ))/((b:ℝ)-(a:ℝ))-1/2 := by
  simp only [rectToHalfSquare,Complex.equivRealProdCLM_symm_apply,Complex.add_re,Complex.ofReal_re,
    Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]

theorem rectToHalfSquare_im (a b c d : ℤ) (z : ℝ × ℝ) :
    (rectToHalfSquare a b c d z).im = (z.2-(c:ℝ))/((d:ℝ)-(c:ℝ))-1/2 := by
  simp only [rectToHalfSquare,Complex.equivRealProdCLM_symm_apply,Complex.add_im,Complex.ofReal_im,
    Complex.mul_I_im,Complex.ofReal_re,zero_add]

theorem rectToHalfSquare_injective {a b c d : ℤ} (hab : a < b) (hcd : c < d) :
    Injective (rectToHalfSquare a b c d) := by
  have H : (a:ℝ) < (b:ℝ) := by exact_mod_cast hab
  have I : (c:ℝ) < (d:ℝ) := by exact_mod_cast hcd
  intro u v h
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  simp only [rectToHalfSquare_re] at hx
  simp only [rectToHalfSquare_im] at hy
  have hx' : (u.1-(a:ℝ))/((b:ℝ)-(a:ℝ)) = (v.1-(a:ℝ))/((b:ℝ)-(a:ℝ)) := by linarith only [hx]
  have hy' : (u.2-(c:ℝ))/((d:ℝ)-(c:ℝ)) = (v.2-(c:ℝ))/((d:ℝ)-(c:ℝ)) := by linarith only [hy]
  have h₁ := (div_left_inj' (sub_ne_zero.mpr H.ne')).mp hx'
  have h₂ := (div_left_inj' (sub_ne_zero.mpr I.ne')).mp hy'
  exact Prod.ext (by linarith only [h₁]) (by linarith only [h₂])

theorem rectToHalfSquare_mem {a b c d : ℤ} (hab : a < b) (hcd : c < d)
    {z : ℝ × ℝ} (hz : z ∈ Set.Icc (a:ℝ) (b:ℝ) ×ˢ Set.Icc (c:ℝ) (d:ℝ)) :
    |(rectToHalfSquare a b c d z).re| ≤ (1/2:ℝ) ∧ |(rectToHalfSquare a b c d z).im| ≤ (1/2:ℝ) := by
  have H : (a:ℝ) < (b:ℝ) := by exact_mod_cast hab
  have I : (c:ℝ) < (d:ℝ) := by exact_mod_cast hcd
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hz
  have p := div_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr H.le)
  have q := (div_le_one (sub_pos.mpr H)).mpr (sub_le_sub_right h₂ _)
  have r := div_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr I.le)
  have s := (div_le_one (sub_pos.mpr I)).mpr (sub_le_sub_right h₄ _)
  rw [rectToHalfSquare_re,rectToHalfSquare_im]
  exact ⟨abs_le.mpr ⟨by linarith only [p],by linarith only [q]⟩,
    abs_le.mpr ⟨by linarith only [r],by linarith only [s]⟩⟩

#print axioms rectToHalfSquare_injective
#print axioms rectToHalfSquare_mem

end KiwiLean.R404.Triangular

