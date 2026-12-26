import KiwiLean.R404.QuadOpposite

/-! Linear interpolation supplies an exact lattice run
on every integral multiple, with no rounding error there. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
def floorStart (w : Bool) (n : ℕ) := -(n:ℤ)+1-rise w
def floorStop (w : Bool) (x : ℝ) (n : ℕ) := ⌊x*n⌋-(n:ℤ)-rise w

theorem floor_limit (x : ℝ) :
    Tendsto (fun n : ℕ => (⌊x*n⌋:ℝ)/n) atTop (𝓝 x) := by
  have t : Tendsto (fun n : ℕ => x-(n:ℝ)⁻¹) atTop (𝓝 x) := by
    simpa only [Function.comp_apply,sub_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_sub x
  apply t.squeeze' tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n pos
    have np : 0 < (n:ℝ) := by exact_mod_cast pos
    rw [le_div_iff₀ np,sub_mul,inv_mul_cancel₀ np.ne']
    exact (sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one _)).le
  filter_upwards [eventually_gt_atTop 0] with n pos
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr (Int.floor_le _)

theorem multiple {k : ℕ} (kp : 0 < k) (i : ℤ) (m : ℕ) :
    ⌊(2*(i:ℝ)/k)*((k*m:ℕ):ℝ)⌋ = i*(2*(m:ℤ)) := by
  have eq : (2*(i:ℝ)/k)*((k*m:ℕ):ℝ) = ((i*(2*(m:ℤ)):ℤ):ℝ) := by
    push_cast
    field_simp
  rw [eq,Int.floor_intCast]

#print axioms multiple
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
