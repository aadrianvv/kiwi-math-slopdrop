import KiwiLean.R398.PeelLogLift
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Integrating the logarithmic derivative along a radius

The derivative bound is uniform on every disk of radius one minus
the current modulus. Integrating gives a coarse but universal
polynomial lower bound for distance to every omitted point.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Distortion.LogLift

open Set Metric Filter
open scoped Topology
noncomputable section

variable {f : ℂ → ℂ} {b : ℂ} (L : LogLift f b 0 1)

theorem radial {w : ℂ} (hw : ‖w‖ = 1) {r : ℝ} (rp : 0 ≤ r) (rs : r < 1) :
    ‖L.g ((r:ℂ)*w) - L.g 0‖ ≤ -1024*Real.log (1-r) := by
  let z := fun t : ℝ => (t:ℂ)*w
  let p := fun t => L.g (z t) - L.g 0
  let B := fun t => -1024*Real.log (1-t)
  have size (t : ℝ) (ht : t ∈ Icc 0 r) : ‖z t‖ = t := by
    rw [show z t = (t:ℂ)*w from rfl,norm_mul,hw,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg ht.1]
  have dp (t : ℝ) (ht : t ∈ Icc 0 r) : 0 < 1-t := sub_pos.mpr (ht.2.trans_lt rs)
  have reg (t : ℝ) (ht : t ∈ Icc 0 r) : HasDerivAt p (w * deriv L.g (z t)) t := by
    have mem : z t ∈ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right,size t ht];exact ht.2.trans_lt rs
    have dz : HasDerivAt z w t := by
      simpa only [Complex.ofReal_one,one_mul,id_eq] using
        (hasDerivAt_id' t).ofReal_comp.mul_const w
    exact (((L.diff.differentiableAt (isOpen_ball.mem_nhds mem)).hasDerivAt.scomp
      t dz).sub_const (L.g 0))
  have bound (t : ℝ) (ht : t ∈ Icc 0 r) : HasDerivAt B (1024/(1-t)) t := by
    have h := (((hasDerivAt_id' t).const_sub 1).log (dp t ht).ne').const_mul (-1024)
    exact h.congr_deriv (by ring)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun t ht => (reg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (reg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [p,z,B] : ‖p 0‖ ≤ B 0)
    (fun t ht => (bound t ht).continuousAt.continuousWithinAt)
    (fun t ht => (bound t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  apply h _ (right_mem_Icc.mpr rp)
  intro t ht
  have ht' := Ico_subset_Icc_self ht
  rw [norm_mul,hw,one_mul,le_div_iff₀ (dp t ht')]
  apply L.local_bound (dp t ht')
  intro y hy
  rw [mem_ball]
  exact (dist_triangle y (z t) 0).trans_lt (by
    rw [dist_zero_right,size t ht'];linarith only [mem_ball.mp hy])

theorem change {z : ℂ} (hz : ‖z‖ < 1) :
    ‖L.g z - L.g 0‖ ≤ -1024*Real.log (1-‖z‖) := by
  have h := L.radial (Complex.norm_exp_ofReal_mul_I z.arg) (norm_nonneg _) hz
  rwa [Complex.norm_mul_exp_arg_mul_I] at h

include L in
theorem clearance {z : ℂ} (hz : ‖z‖ < 1) :
    dist (f 0) b * (1-‖z‖) ^ (1024:ℝ) ≤ dist (f z) b := by
  have hz' : z ∈ ball (0:ℂ) 1 := by rwa [mem_ball,dist_zero_right]
  rw [dist_eq_norm,dist_eq_norm,← L.value _ hz',← L.value _ (mem_ball_self zero_lt_one),
    Complex.norm_exp,Complex.norm_exp,Real.rpow_def_of_pos (sub_pos.mpr hz),← Real.exp_add,
    Real.exp_le_exp]
  have cmp := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (L.change hz))
  rw [Complex.sub_re] at cmp
  linarith only [cmp]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.Distortion.LogLift
