import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Convex.KreinMilman

/-! Tangential and normal localization of the points whose exterior
supporting balls see one fixed point y. -/
namespace KiwiLean.P9a.Geometry
open Set Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} {v u n m y p : E} {s R : ℝ}

def Supports (P : Set E) (v n : E) : Prop :=
  v ∈ P ∧ ‖n‖ = 1 ∧ ∀ w ∈ P, ⟪n,w-v⟫ ≤ 0

def capBall (v n : E) (R s : ℝ) : Set E := closedBall (v+R • n) s

theorem mem_capBall : y ∈ capBall v n R s ↔ ‖v+R • n-y‖ ≤ s := by
  rw [capBall, mem_closedBall, dist_comm, dist_eq_norm]

theorem support_dist (hv : Supports P v n) (hp : p ∈ P) :
    R ≤ ‖v+R • n-p‖ := by
  have hh := hv.2.2 p hp
  have hi := real_inner_le_norm n (v+R • n-p)
  rw [inner_sub_right] at hh
  rw [inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hv.2.1] at hi
  linarith

theorem closest_point (hc : Convex ℝ P) (hk : IsCompact P) (he : P.Nonempty) (y : E) :
    ∃ p ∈ P, ∀ w ∈ P, ⟪y-p,w-p⟫ ≤ 0 := by
  obtain ⟨p, hp, hh⟩ := exists_norm_eq_iInf_of_complete_convex he hk.isComplete hc y
  exact ⟨p, hp, (norm_eq_iInf_iff_real_inner_le_zero hc hp).mp hh⟩

theorem tangent_bound (hR : 0 < R) (hp : p ∈ P) (hy : ∀ w ∈ P, ⟪y-p,w-p⟫ ≤ 0)
    (hv : Supports P v n) (hb : y ∈ capBall v n R s) :
    ‖v-p‖ ≤ s := by
  have hs := mem_capBall.mp hb
  by_cases he : v = p
  · rw [he, sub_self, norm_zero]
    exact (norm_nonneg _).trans hs
  have hi := (real_inner_le_norm (v+R • n-y) (v-p)).trans
    (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  rw [show v+R • n-y = (v-p) + R • n - (y-p) by abel,
    inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hi
  have hh : 0 ≤ ⟪n,v-p⟫ := by
    rw [← neg_sub p v, inner_neg_right]
    exact neg_nonneg.mpr (hv.2.2 p hp)
  apply (mul_le_mul_iff_left₀ (norm_sub_pos_iff.mpr he)).mp
  nlinarith only [hi, hy _ hv.1, mul_nonneg hR.le hh]

theorem normal_bound (hR : 0 < R)
    (hv : Supports P v n) (hu : Supports P u m)
    (hb : y ∈ capBall v n R s) (hc : y ∈ capBall u m R s) :
    -(2*s^2/R) ≤ ⟪m,v-u⟫ ∧ ⟪m,v-u⟫ ≤ 0 := by
  refine ⟨?_, hu.2.2 _ hv.1⟩
  have he : ‖(v-u)+R • (n-m)‖ ≤ s+s := by
    rw [show (v-u)+R • (n-m) = (v+R • n-y)-(u+R • m-y) by rw [smul_sub]; abel]
    exact (norm_sub_le _ _).trans (add_le_add (mem_capBall.mp hb) (mem_capBall.mp hc))
  have hi := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm (n-m) (v-u),
    inner_sub_left] at hi
  have hh : 0 ≤ ⟪n,v-u⟫ := by
    rw [← neg_sub u v, inner_neg_right]
    exact neg_nonneg.mpr (hv.2.2 _ hu.1)
  rw [← neg_div, div_le_iff₀ hR]
  nlinarith only [hi, mul_nonneg hR.le hh, sq_nonneg ‖v-u‖, sq_nonneg ‖R • (n-m)‖]

#print axioms tangent_bound
#print axioms normal_bound
end
end KiwiLean.P9a.Geometry
