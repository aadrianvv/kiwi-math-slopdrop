import KiwiLean.R404.QuadSquareCone
import KiwiLean.R404.QuadSquareStep

/-! Every point of the closed rhombus has a nearby interior
center with a uniformly bounded chart discrepancy. The mesh cost
goes to zero by the cone estimate at the origin. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
theorem inset {n : ℕ} (big : 4 ≤ n) {z : ℂ} (hz : z ∈ closure (tileRegion (sites n))) :
    ∃ x ∈ sites (n-2), dist z (center x) ≤ 5 ∧
      dist ((charts n).project z) ((charts n).project (center x)) ≤ 9*meshAt n := by
  rw [closure_tiles] at hz
  obtain ⟨x,hx⟩ := mem_iUnion.mp hz
  obtain ⟨m,h⟩ := mem_iUnion.mp hx
  obtain ⟨y,ym,xy,dxy⟩ := shrink (charts n) m (k:=n-1) (by omega) (by rwa [Nat.sub_add_cancel (by omega)])
  have yn : y ∈ sites n := fun b => (ym b).trans (by omega)
  obtain ⟨w,wm,yw,dyw⟩ := shrink (charts n) yn (k:=n-2) (by omega)
    (by rwa [show n-2+1 = n-1 by omega])
  let p := (charts n).project
  have zx : dist (p z) (p (center x)) ≤ meshAt n := (charts n).power_mesh _ m _ h _ (center_tile _)
  refine ⟨w,wm,?_,?_⟩
  · linarith only [tile_bound h,xy,yw,dist_triangle z (center x) (center y),
      dist_triangle z (center y) (center w)]
  change dist (p z) (p (center w)) ≤ _
  change dist (p (center x)) (p (center y)) ≤ _ at dxy
  change dist (p (center y)) (p (center w)) ≤ _ at dyw
  linarith only [zx,dxy,dyw,dist_triangle (p z) (p (center x)) (p (center y)),
    dist_triangle (p z) (p (center y)) (p (center w))]

theorem scale_big : Tendsto lengthScale atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)

theorem radius_big : Tendsto (fun n => radius (sites n)) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [scale_big.eventually (eventually_ge_atTop (2*b)),eventually_ge_atTop 4] with n a h
  have le := (cone h ((domain (n-2)).2.1)).radius_bound (charts n)
  linarith

theorem mesh_small : Tendsto meshAt atTop (𝓝 0) := by
  unfold meshAt
  simpa only [Function.comp_apply,mul_zero] using
    ((tendsto_rpow_neg_atTop holder_pos).comp radius_big).const_mul tileConstant

#print axioms inset
#print axioms mesh_small
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
