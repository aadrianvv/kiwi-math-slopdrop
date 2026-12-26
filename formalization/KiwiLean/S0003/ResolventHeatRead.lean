import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LeftRight

namespace KiwiLean.S0003
open Filter Set Real
open scoped Topology
noncomputable section

/-- The actual heat multiplier of a shifted positive contraction resolvent.
Zero resolvent eigenspaces are killed, rather than assigned heat mass 1. -/
def resolventHeatRead (t s : ℝ) : ℝ := if 0<s then exp (-t*(s⁻¹-1)) else 0

/-- For every positive time, the heat read is continuous even at the zero
resolvent eigenvalue. This is the endpoint needed for a uniform polynomial
approximation with zero constant coefficient. -/
theorem resolvent_heat_read_continuous {t : ℝ} (ht : 0<t) : Continuous (resolventHeatRead t) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  rcases lt_trichotomy s 0 with hs|rfl|hs
  · have H : resolventHeatRead t =ᶠ[𝓝 s] (fun _=>0) := by
      filter_upwards [gt_mem_nhds hs] with x hx
      exact ite_eq_right (not_lt.mpr hx.le)
    exact continuousAt_const.congr H.symm
  · apply continuousAt_iff_continuous_left'_right'.mpr
    constructor
    · have H : resolventHeatRead t =ᶠ[𝓝[<] (0:ℝ)] (fun _=>0) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact ite_eq_right (not_lt.mpr hx.le)
      change Tendsto (resolventHeatRead t) (𝓝[<] (0:ℝ)) (𝓝 (resolventHeatRead t 0))
      rw [show resolventHeatRead t 0=0 by simp [resolventHeatRead]]
      exact tendsto_const_nhds.congr' H.symm
    · have hInv : Tendsto (fun s:ℝ=>s⁻¹-1) (𝓝[>] (0:ℝ)) atTop := by
        simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right (𝓝[>] (0:ℝ)) (-1) tendsto_inv_nhdsGT_zero
      have hm : Tendsto (fun s:ℝ => (-t)*(s⁻¹-1)) (𝓝[>] (0:ℝ)) atBot :=
        hInv.const_mul_atTop_of_neg (neg_lt_zero.mpr ht)
      have H : (fun s:ℝ=>exp (-t*(s⁻¹-1))) =ᶠ[𝓝[>] (0:ℝ)] resolventHeatRead t := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (ite_eq_left hx).symm
      change Tendsto (resolventHeatRead t) (𝓝[>] (0:ℝ)) (𝓝 (resolventHeatRead t 0))
      rw [show resolventHeatRead t 0=0 by simp [resolventHeatRead]]
      exact (tendsto_exp_atBot.comp hm).congr' H
  · have H : (fun x:ℝ=>exp (-t*(x⁻¹-1))) =ᶠ[𝓝 s] resolventHeatRead t := by
      filter_upwards [lt_mem_nhds hs] with x hx
      exact (ite_eq_left hx).symm
    exact ((continuousAt_const.mul ((continuousAt_id.inv₀ hs.ne').sub continuousAt_const)).rexp :
      ContinuousAt (fun x:ℝ=>exp (-t*(x⁻¹-1))) s).congr H

@[simp] theorem resolvent_heat_read_zero (t : ℝ) : resolventHeatRead t 0=0 := by simp [resolventHeatRead]

theorem resolvent_heat_read_bounds {t s : ℝ} (ht : 0≤t) (hs : s∈Icc 0 1) :
    0≤resolventHeatRead t s ∧ resolventHeatRead t s≤1 := by
  by_cases hp : 0<s
  · rw [resolventHeatRead,ite_eq_left hp]
    refine ⟨(exp_pos _).le,exp_le_one_iff.mpr ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sub_nonneg.mpr ((one_le_inv₀ hp).mpr hs.2))
  · simp [resolventHeatRead,hp]

#print axioms resolvent_heat_read_continuous
#print axioms resolvent_heat_read_bounds
end
end KiwiLean.S0003
