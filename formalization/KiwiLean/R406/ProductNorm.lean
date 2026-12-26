import KiwiLean.R406.Phase

/-! The three product inequalities used for the exterior comparison.
The estimates apply to the translated product even when the initial
function has an arbitrary zero at the original origin. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace PositiveProduct
variable {f : ℂ → ℂ} {E : ℕ → ℝ} (p : PositiveProduct f E)
include p

theorem lower_left {z : ℂ} (hz : z.re ≤ 0) : 1 ≤ ‖f z / f 0‖ := by
  apply ge_of_tendsto (p.prod z).norm
  refine Eventually.of_forall fun s => ?_
  rw [norm_prod]
  apply Finset.one_le_prod₀
  intro i _
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.sub_re,Complex.one_re,Complex.div_ofReal_re]
  linarith [div_nonpos_of_nonpos_of_nonneg hz (p.pos i).le]

theorem shift_left {z : ℂ} (hz : z.re ≤ -1) :
    ‖f (z+1) / f 0‖ ≤ ‖f z / f 0‖ := by
  apply le_of_tendsto_of_tendsto (p.prod (z+1)).norm (p.prod z).norm
  refine Eventually.of_forall fun s => ?_
  dsimp only
  rw [norm_prod,norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  have ep := p.pos i
  have en := Complex.ofReal_ne_zero.mpr ep.ne'
  have H (w : ℂ) : 1 - w / (E i:ℂ) = ((E i:ℂ)-w)/(E i:ℂ) := by rw [sub_div,div_self en]
  rw [H,H,norm_div,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,Complex.one_re,
    Complex.one_im]
  linarith

theorem upper_disk {z : ℂ} {r : ℝ} (hr : 2 ≤ r) (hz : ‖z‖ ≤ r) :
    ‖f z / f 0‖ ≤ ‖f (1-(r:ℂ)) / f 0‖^2 := by
  apply le_of_tendsto_of_tendsto (p.prod z).norm ((p.prod (1-r)).norm.pow 2)
  refine Eventually.of_forall fun s => ?_
  dsimp only
  rw [norm_prod,norm_prod,←Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  have ep := p.pos i
  have B : 1+(r-1)/E i ≤ ‖1 - (1-(r:ℂ))/(E i:ℂ)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re,Complex.one_re,Complex.div_ofReal_re,
      Complex.sub_re,Complex.one_re,Complex.ofReal_re,←neg_sub r,neg_div,sub_neg_eq_add]
  have C : ‖1-z/(E i:ℂ)‖ ≤ 1+r/E i := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_div,Complex.norm_real,norm_eq_abs,abs_of_pos ep]
    exact add_le_add_right (div_le_div_of_nonneg_right hz ep.le) _
  apply C.trans
  have D : 0 ≤ (r-1)/E i := div_nonneg (by linarith) ep.le
  apply le_trans _ (pow_le_pow_left₀ (by linarith) B 2)
  have L : r/E i ≤ 2*((r-1)/E i) := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) ep.le
  nlinarith [sq_nonneg ((r-1)/E i)]

end PositiveProduct
end KiwiLean.R406
