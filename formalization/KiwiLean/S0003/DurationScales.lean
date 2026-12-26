import KiwiLean.S0003.SpectralRate

/-! Small-target scales for the principal rate, the one-unit hitting
probability and the time horizon. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ} {β d : ℕ}

lemma radius_power (hr : Tendsto r l (𝓝[>] 0)) (hb : 0 < β) :
    Tendsto (fun i => r i ^ β) l (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have H := (tendsto_nhdsWithin_iff.mp hr).1.pow β
    rw [zero_pow hb.ne'] at H
    exact H
  filter_upwards [hr.eventually self_mem_nhdsWithin] with i hi
  exact pow_pos hi β

theorem duration_large (hr : Tendsto r l (𝓝[>] 0)) (hb : 0 < β) (hd : 0 < d)
    {V κ : ℝ} (vp : 0 < V) (kp : 0 < κ) (A x : ℝ) :
    Tendsto (fun i => V * level d A (r i) x / (κ * r i ^ β)) l atTop := by
  have large := (tendsto_atTop_add_const_right l x (center_large hd hr A)).const_mul_atTop vp
  apply tendsto_atTop_mono' _ _ large
  have B := radius_power hr hb
  have b := (tendsto_nhdsWithin_iff.mp B).1.const_mul κ
  rw [mul_zero] at b
  filter_upwards [large.eventually (eventually_gt_atTop 0),
    B.eventually self_mem_nhdsWithin,b.eventually (gt_mem_nhds zero_lt_one)] with i hi hp hd'
  exact le_div_self hi.le (mul_pos kp hp) hd'.le

end KiwiLean.S0003.Green
