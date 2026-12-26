import KiwiLean.R404.QuadRunFloor
import KiwiLean.R404.QuadWideRun

/-! Exact fractional cutoffs from the lower two corners.
Both limits and the near-full scale condition hold uniformly
for the same strip of slopes. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
theorem floor_height (w : Bool) (x : ℝ) :
    Height w (floorStart w) (floorStop w x) := by
  refine ⟨-2,(x-1)*2,?_,?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n pos
    simp only [floorStart,lengthScale]
    push_cast
    field_simp
    ring
  apply (((floor_limit x).sub_const 1).mul_const 2).congr'
  filter_upwards [eventually_gt_atTop 0] with n pos
  simp only [floorStop,lengthScale]
  push_cast
  field_simp
  ring

theorem floor_near (w : Bool) {δ x : ℝ} (pos : 0 < x)
    (low : 2-δ < x) (hi : x ≤ 2) : Near w δ (floorStart w) (floorStop w x) := by
  filter_upwards [eventually_gt_atTop 0,(floor_limit x).eventually
    (lt_mem_nhds (max_lt pos low))] with n np t
  have pn : (0:ℝ) < n := by exact_mod_cast np
  obtain ⟨p,q⟩ := max_lt_iff.mp t
  have a := (lt_div_iff₀ pn).mp q
  have z := (lt_div_iff₀ pn).mp p
  have b : (⌊x*n⌋:ℝ) ≤ 2*n := (Int.floor_le _).trans (mul_le_mul_of_nonneg_right hi pn.le)
  have ip : 0 < ⌊x*n⌋ := by exact_mod_cast (show (0:ℝ) < ⌊x*n⌋ by linarith)
  have cap : ⌊x*n⌋ ≤ 2*(n:ℤ) := by exact_mod_cast b
  refine ⟨⟨by unfold floorStart;omega,by unfold floorStop;omega,
    by unfold floorStart floorStop;omega⟩,?_,?_⟩
  · rw [show floorStart w n - 1 + rise w = -(n:ℤ) by unfold floorStart;omega]
    simp only [Int.cast_neg,Int.cast_natCast,neg_add_cancel,abs_zero]
    exact mul_nonneg (by linarith only [low,hi]) pn.le
  rw [show floorStop w x n + rise w = ⌊x*n⌋-(n:ℤ) by unfold floorStop;omega]
  push_cast
  rw [abs_le]
  constructor <;> linarith only [a,b]

#print axioms floor_height
#print axioms floor_near
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
