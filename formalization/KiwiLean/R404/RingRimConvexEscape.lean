import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! # A point of the unit disk outside a closed convex set can escape to the circle along a segment.
The separating level is supplied, not a prime-end or boundary-regularity assumption. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Complex
theorem rim_linear_max_ge (L:ℂ→L[ℝ]ℝ) (u:ℂ) (le:‖u‖≤1) :
    ∃ ξ:ℂ,‖ξ‖=1 ∧ L u≤L ξ := by
  by_cases un:L u≤0
  · rcases le_total 0 (L 1) with good|neg
    · exact ⟨1,norm_one,un.trans good⟩
    exact ⟨-1,by simp,by rw [map_neg];linarith only [un,neg]⟩
  have lu:0<L u:=lt_of_not_ge un
  have n:0<‖u‖:=norm_pos_iff.mpr (fun z=>by rw [z,map_zero] at lu;exact lt_irrefl _ lu)
  refine ⟨‖u‖⁻¹ • u,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr n.le),inv_mul_cancel₀ n.ne']
  rw [map_smul,smul_eq_mul]
  exact le_mul_of_one_le_left lu.le ((one_le_inv₀ n).mpr le)

theorem rim_convex_escape {C:Set ℂ} (cv:Convex ℝ C) (cl:IsClosed C) {u:ℂ}
    (unit:u∈closedBall (0:ℂ) 1) (out:u∉C) :
    ∃ξ:ℂ,‖ξ‖=1 ∧ segment ℝ u ξ⊆closedBall (0:ℂ) 1 ∧ Disjoint (segment ℝ u ξ) C := by
  obtain ⟨L,r,wall,up⟩:=geometric_hahn_banach_closed_point cv cl out
  obtain ⟨ξ,xi,far⟩:=rim_linear_max_ge L u (mem_closedBall_zero_iff.mp unit)
  have cut:segment ℝ u ξ⊆{z:ℂ|r≤L z}:=
    (convex_halfSpace_ge (.mk L.map_add L.map_smul) r).segment_subset up.le (up.le.trans far)
  exact ⟨ξ,xi,(convex_closedBall (0:ℂ) 1).segment_subset unit (mem_closedBall_zero_iff.mpr xi.le),
    disjoint_left.mpr fun _ mem bad=>(not_lt_of_ge (cut mem)) (wall _ bad)⟩
#print axioms rim_convex_escape
end KiwiLean.R404.RingTransfer
