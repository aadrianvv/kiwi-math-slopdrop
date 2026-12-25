import KiwiLean.R404.RingAngularPitch
import KiwiLean.R404.RingDyadicPacketBudget
import Mathlib.Analysis.SpecificLimits.Basic
/-! For every fixed physical aperture the dyadic pitch goes to zero.
Cutoffs may depend on the aperture, never on the eventual board. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Filter Finset
open scoped Topology BigOperators
theorem pitch_tendsto_zero (u:ℝ):Tendsto (rowPitch u) atTop (𝓝 0):=by
  have inv:Tendsto (fun n:ℕ=>((2:ℝ)^n)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num))
  change Tendsto (fun n:ℕ=>u/(2:ℝ)^n) atTop (𝓝 0)
  simpa only [div_eq_mul_inv,mul_zero] using inv.const_mul u
theorem total_two_child_spare (m:ℕ)(v f:ℕ→ℝ){K η:ℝ}(pos:0≤η)
    (total:(∑j∈range m,v j)≤8*K)(one:∀j<2*m,f j≤v (j/2)*η):
    (∑j∈range (2*m),f j)≤16*K*η:=by
  calc
    _ ≤ ∑j∈range (2*m),v (j/2)*η:=sum_le_sum (fun j hj=>one j (mem_range.mp hj))
    _ = (2*(∑j∈range m,v j))*η:=by
      rw [←sum_mul]
      rw [double_parent_sum m v]
    _ ≤ 16*K*η:=mul_le_mul_of_nonneg_right (by linarith only [total]) pos
#print axioms pitch_tendsto_zero
#print axioms total_two_child_spare
end KiwiLean.R404.RingTransfer
