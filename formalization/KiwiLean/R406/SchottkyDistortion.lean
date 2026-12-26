import KiwiLean.R406.SchottkyInteger
import KiwiLean.R406.SchottkyHeight

/-! A disk form of Schottky's theorem. The bound also controls approaches to zero and one. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky

private theorem im_bound {v w : ℂ} {B : ℝ} (p : 0 ≤ B)
    (h : ∀ n : ℤ, ‖v-n‖ ≤ B*(2*‖w-n‖+1)) :
    |v.im| ≤ B*(3 + 2*|w.im|) := by
  obtain ⟨n,en⟩ := closest w
  have a := abs_im_le_norm (v-n)
  rw [sub_im,intCast_im,sub_zero] at a
  exact a.trans ((h n).trans (mul_le_mul_of_nonneg_left (by linarith) p))

theorem distortion {f : ℂ → ℂ} {r R : ℝ} (rp : 0 < r) (rr : r < R)
    (df : DifferentiableOn ℂ f (ball 0 R)) (ne : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0 ∧ f z ≠ 1)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    |height (f z)| ≤ Real.exp (price r R) * (3+2*|height (f 0)|) ∧
    |height (f 0)| ≤ Real.exp (price r R) * (3+2*|height (f z)|) := by
  obtain ⟨g,dg,ng,eq⟩ := integer_lift (rp.trans rr) df ne
  have b := integer_dist rp rr dg ng hz
  rw [eq z (mem_ball_zero_iff.mpr (hz.trans_lt rr)),eq 0 (mem_ball_self (rp.trans rr)),
    abs_neg,abs_neg]
  exact ⟨im_bound (Real.exp_pos _).le (fun n => (b n).1),
    im_bound (Real.exp_pos _).le (fun n => (b n).2)⟩

theorem stays_large {f : ℂ → ℂ} {r R : ℝ} (rp : 0 < r) (rr : r < R)
    (df : DifferentiableOn ℂ f (ball 0 R)) (ne : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0 ∧ f z ≠ 1)
    (large : 3 * Real.exp (price r R) < height (f 0)) {z : ℂ} (hz : ‖z‖ ≤ r) :
    1 < ‖f z‖ := by
  have p : 0 < height (f 0) := lt_trans (by positivity) large
  have q : 1 < ‖f 0‖ := (Real.log_pos_iff (norm_nonneg _)).mp
    (by unfold height at p; rwa [lt_div_iff₀ Real.two_pi_pos, zero_mul] at p)
  by_contra! h
  have c := df.continuousOn.norm.mono (closedBall_subset_ball rr)
  obtain ⟨x,hx,e⟩ := (convex_closedBall (0:ℂ) r).isPreconnected.intermediate_value₂
    (mem_closedBall_zero_iff.mpr hz) (mem_closedBall_self rp.le) c continuousOn_const h q.le
  have a := (distortion rp rr df ne (mem_closedBall_zero_iff.mp hx)).2
  rw [show height (f x) = 0 by simp [height,show ‖f x‖ = 1 from e],
    abs_zero,abs_of_pos p] at a
  linarith

#print axioms distortion
end Schottky
end KiwiLean.R406
