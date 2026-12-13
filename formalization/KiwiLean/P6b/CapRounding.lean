import KiwiLean.P6b.FloorStirling
import KiwiLean.P6b.DeleteTwoFiber

/-! Round a real normalized fiber cap to a mesh cap. -/
namespace KiwiLean.P6b
open Finset Filter
open scoped Topology
noncomputable section

theorem floor_cap_condition {z : ℝ} (_hz : 0 ≤ z) {K l : ℕ} (hK : 0 < K)
    (hl : (l : ℝ)/(K:ℝ) ≤ z) : l ≤ FloorParts.big K z := by
  unfold FloorParts.big
  have hK' : (0:ℝ) < K := by positivity
  exact Nat.le_floor ((div_le_iff₀ hK').mp hl |>.trans_eq (mul_comm z K))

theorem floor_cap_ratio {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun K : ℕ ↦ (FloorParts.big K z : ℝ)/(K:ℝ)) atTop (𝓝 z) := by
  have H := (tendsto_const_nhds (x := z)).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' H tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with K hK
    have hK' : (0:ℝ) < K := by positivity
    have he := (FloorParts.error_bounds K hz).2
    unfold FloorParts.error at he
    apply (le_div_iff₀ hK').2
    change (z-1/(K:ℝ))*(K:ℝ) ≤ FloorParts.big K z
    rw [sub_mul,div_mul_cancel₀ _ hK'.ne']
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with K hK
    have hK' : (0:ℝ) < K := by positivity
    exact (div_le_iff₀ hK').2 (by
      have he := (FloorParts.error_bounds K hz).1
      unfold FloorParts.error at he
      linarith)

theorem floor_cap_plus_ratio {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun K : ℕ ↦ ((FloorParts.big K z : ℝ)+1)/(K:ℝ)) atTop (𝓝 z) := by
  have H := (floor_cap_ratio hz).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at H
  simpa only [add_div] using H

#print axioms floor_cap_condition
#print axioms floor_cap_ratio
#print axioms floor_cap_plus_ratio
end
end KiwiLean.P6b
