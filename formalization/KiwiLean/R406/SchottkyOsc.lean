import KiwiLean.R406.SchottkyDerivative
import KiwiLean.R406.SchottkyLattice

/-! The hyperbolic-cosine lift has uniformly bounded oscillation on each smaller disk. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky

def price (r R : ℝ) := 64 * (4 + 2*Real.pi) / ((R+r)/2-r) * r

theorem oscillation {f : ℂ → ℂ} {r R : ℝ} (rp : 0 < r) (rr : r < R)
    (df : DifferentiableOn ℂ f (ball 0 R))
    (miss : ∀ z ∈ ball (0:ℂ) R, ∀ k : ℤ, cosh (f z) ≠ k)
    {z : ℂ} (hz : ‖z‖ ≤ r) : ‖f z - f 0‖ ≤ price r R := by
  let t := (R+r)/2
  have rt : r < t := by unfold t;linarith
  have tr : t < R := by unfold t;linarith
  have om : Omits f R (4 + 2*Real.pi) := by
    intro y
    obtain ⟨b,hb,k,eq⟩ := cosh_lattice y
    exact ⟨b,hb,fun w hw e => miss w hw k (by rw [e,eq])⟩
  let D := 64 * (4 + 2*Real.pi) / (t-r)
  have dp : 0 ≤ D := by unfold D; have := sub_pos.mpr rt;positivity
  have b (w : ℂ) (hw : w ∈ closedBall (0:ℂ) r) : ‖deriv f w‖ ≤ D := by
    have le := mem_closedBall_zero_iff.mp hw
    have a := derivative_bound (rp.trans rt) tr df om (le.trans rt.le)
    exact (le_div_iff₀ (sub_pos.mpr rt)).mpr (by nlinarith [norm_nonneg (deriv f w)])
  have B := (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => df.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball rr hw))) b
    (mem_closedBall_self rp.le) (mem_closedBall_zero_iff.mpr hz)
  rw [sub_zero] at B
  exact B.trans (mul_le_mul_of_nonneg_left hz dp)

theorem cosh_bounds (z : ℂ) :
    ‖cosh z‖ ≤ Real.exp |z.re| ∧ Real.exp |z.re| ≤ 2 * ‖cosh z‖ + 1 := by
  have a : ‖exp z‖ ≤ Real.exp |z.re| := by rw [norm_exp]; exact Real.exp_le_exp.mpr (le_abs_self _)
  have b : ‖exp (-z)‖ ≤ Real.exp |z.re| := by
    rw [norm_exp,neg_re];exact Real.exp_le_exp.mpr (neg_le_abs _)
  have h : ‖cosh z‖ = ‖exp z + exp (-z)‖ / 2 := by rw [cosh,norm_div,norm_ofNat]
  constructor
  · linarith [norm_add_le (exp z) (exp (-z))]
  · rcases le_total 0 z.re with hz | hz
    · have l := norm_sub_le (exp z + exp (-z)) (exp (-z))
      rw [add_sub_cancel_right,norm_exp,norm_exp,neg_re] at l
      rw [abs_of_nonneg hz]
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)]
    · have l := norm_sub_le (exp z + exp (-z)) (exp z)
      rw [add_sub_cancel_left,norm_exp,norm_exp,neg_re] at l
      rw [abs_of_nonpos hz]
      linarith [Real.exp_le_one_iff.mpr hz]

end Schottky
end KiwiLean.R406
