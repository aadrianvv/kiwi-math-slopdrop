import KiwiLean.R406.FactorProduct
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The folded product with summable reciprocal radii is entire and has only positive real zeros. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate

namespace Fold

def canonical (E : ℕ → ℝ) (z : ℂ) := ∏' i, (1-z/(E i:ℂ))

variable {E : ℕ → ℝ} (p : ∀ i, 0 < E i) (s : Summable (fun i => (E i)⁻¹))
include p s

theorem canonical_prod (z : ℂ) : HasProd (fun i => 1-z/(E i:ℂ)) (canonical E z) := by
  refine Multipliable.hasProd ?_
  simp only [sub_eq_add_neg]
  refine multipliable_one_add_of_summable ((s.mul_left ‖z‖).congr fun i => ?_)
  rw [norm_neg,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (p i),div_eq_mul_inv]

theorem canonical_entire : Differentiable ℂ (canonical E) := by
  intro z
  let R := ‖z‖ + 1
  let U := ball (0:ℂ) R
  let F (i : ℕ) (w : ℂ) := -(w / E i)
  have b : ∀ᶠ i in cofinite, ∀ w ∈ U, ‖F i w‖ ≤ R * (E i)⁻¹ := by
    refine Eventually.of_forall (fun i w hw => ?_)
    unfold F
    rw [norm_neg,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (p i),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hw).le (inv_pos.mpr (p i)).le
  have H := Summable.hasProdLocallyUniformlyOn_one_add (f := F) isOpen_ball (s.mul_left R) b
    (by intro i;unfold F;fun_prop)
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at H
  have D := H.differentiableOn (Eventually.of_forall (fun t => by
    change DifferentiableOn ℂ (fun w => ∏ i ∈ t, (1 + F i w)) U
    unfold F; fun_prop)) isOpen_ball
  have hz : z ∈ U := mem_ball_zero_iff.mpr (by unfold R;linarith)
  simpa only [canonical,F,sub_eq_add_neg] using! D.differentiableAt (isOpen_ball.mem_nhds hz)

theorem canonical_root {z : ℂ} (e : canonical E z = 0) : ∃ n, z = (E n:ℂ) := by
  by_contra! no
  have ne := tprod_one_add_ne_zero_of_summable (f := fun i => -(z / (E i:ℂ)))
    (fun i => by
      rw [←sub_eq_add_neg,ne_eq,sub_eq_zero,eq_comm,div_eq_iff (Complex.ofReal_ne_zero.mpr
        (p i).ne'),one_mul]
      exact no i) (by
      refine (s.mul_left ‖z‖).congr fun i => ?_
      rw [norm_neg,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (p i),div_eq_mul_inv])
  exact ne (by simpa only [canonical,sub_eq_add_neg] using e)

end Fold
end KiwiLean.R406
