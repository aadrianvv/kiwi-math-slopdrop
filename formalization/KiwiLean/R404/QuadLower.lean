import KiwiLean.R404.QuadCornerGap

/-! Distinct corners remain separated by a fixed chord
distance throughout sufficiently fine discretizations. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
theorem corner_lower {n : ℕ} (tiny : meshAt n ≤ 1/100) {w t u v : Bool}
    (ne : (w,t) ≠ (u,v)) :
    13/10 ≤ dist (image n w t) (image n u v) := by
  have large (a b) : 99/100 ≤ ‖image n a b‖ :=
    le_trans (by linarith) (image_lower n a b)
  have diag (a b) : 13/10 ≤ dist (image n a (!a)) (image n b b) := by
    rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 13/10) dist_nonneg,perpendicular]
    linarith only [pow_le_pow_left₀ (by norm_num) (large a (!a)) 2,
      pow_le_pow_left₀ (by norm_num) (large b b) 2]
  have opp (a b) : 13/10 ≤ dist (image n a b) (image n (!a) (!b)) := by
    rw [antipode,dist_eq_norm,sub_neg_eq_add,← two_mul,norm_mul,Complex.norm_ofNat]
    linarith only [large a b]
  have either (a b : Bool) : b = a ∨ b = !a := by cases a <;> cases b <;> decide
  rcases either w t with a|a <;> rcases either u v with b|b <;> subst t v
  · rcases either w u with c|c <;> subst u
    · exact (ne rfl).elim
    exact opp w w
  · rw [dist_comm]; exact diag _ _
  · exact diag _ _
  rcases either w u with c|c <;> subst u
  · exact (ne rfl).elim
  exact opp _ _

#print axioms corner_lower
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
