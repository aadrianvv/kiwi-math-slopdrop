import KiwiLean.R406.SchottkyLower

/-! A Bloch estimate for functions omitting a relatively dense set. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky

def Omits (f : ℂ → ℂ) (R C : ℝ) :=
  ∀ y : ℂ, ∃ b : ℂ, ‖y-b‖ ≤ C ∧ ∀ z ∈ ball (0:ℂ) R, f z ≠ b

theorem peak_bound {f : ℂ → ℂ} {a : ℂ} {r R C : ℝ} (rp : 0 < r)
    (df : DifferentiableOn ℂ f (ball 0 R)) (misses : Omits f R C)
    (sm : ball a r ⊆ ball (0:ℂ) R)
    (bd : ∀ w ∈ ball a r, ‖deriv f w‖ ≤ 2 * ‖deriv f a‖) :
    ‖deriv f a‖ * r ≤ 32*C := by
  obtain ⟨b,ab,miss⟩ := misses (f a)
  have ss : closure (ball a (r/8)) ⊆ ball (0:ℂ) R :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball (by linarith : r/8 < r)).trans sm)
  let h := fun z => (f z - b)⁻¹
  have dh : DiffContOnCl ℂ h (ball a (r/8)) := by
    exact (((df.sub_const b).inv (fun w hw => sub_ne_zero.mpr (miss w hw))).mono ss).diffContOnCl
  have cp := (norm_nonneg _).trans ab
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr (miss a (sm (mem_ball_self rp))))
  by_contra! contra
  let B := ‖deriv f a‖ * r/16 - C
  have large : ‖f a-b‖ < B := by unfold B; linarith
  have boundary (z) (hz : z ∈ frontier (ball a (r/8))) : ‖h z‖ ≤ B⁻¹ := by
    rw [frontier_ball a (by positivity : r/8 ≠ 0)] at hz
    have le := disk_lower rp (df.mono sm) bd (sphere_subset_closedBall hz)
    rw [mem_sphere_iff_norm] at hz
    rw [hz] at le
    unfold h
    rw [norm_inv]
    apply inv_anti₀ (p.trans large)
    have l := norm_sub_le (f z-b) (f a-b)
    rw [sub_sub_sub_cancel_right] at l
    unfold B;linarith
  have small := norm_le_of_forall_mem_frontier_norm_le isBounded_ball dh boundary
    (subset_closure (mem_ball_self (by positivity)))
  unfold h at small
  rw [norm_inv] at small
  exact (inv_lt_inv₀ (p.trans large) p).mpr large |>.not_ge small

end Schottky
end KiwiLean.R406
