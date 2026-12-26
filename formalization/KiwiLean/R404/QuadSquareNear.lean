import KiwiLean.R404.QuadSquareLimit

/-! Uniform continuity of normalized coordinates in scaled
physical distance, including pairs of points on the tile boundary. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
theorem inner_close {n : ℕ} (big : 4 ≤ n) {x y : Site} (hx : x ∈ sites (n-2))
    (hy : y ∈ sites (n-2)) {m t : ℝ} (mp : 0 < m) (tp : 0 < t)
    (ts : t < 1) (tiny : m*t ≤ 1) (near : dist (center x) (center y) ≤ t*lengthScale n/4) :
    dist ((charts n).project (center x)) ((charts n).project (center y)) ≤
      2*(9*(slopeFactor m / holder)) := by
  let L := lengthScale n
  let z := (((1-t:ℝ):ℂ)*center x)
  have a := cone big hx
  have b := cone big hy
  have width : m*(t*L/2) ≤ radius (sites n) := by
    have le := a.radius_bound (charts n)
    exact le_trans (by unfold L;linarith only [mul_le_mul_of_nonneg_right tiny a.width.le]) le
  have left := a.subcone tp ts (x:=z) (by rw [dist_self];have := a.width;positivity)
  have right := b.subcone tp ts (x:=z) (by
    unfold z
    rw [dist_eq_norm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr ts),← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (sub_le_self _ tp.le)).trans near)
  have l := left.distance (charts n) (by norm_num) mp width
  have r := right.distance (charts n) (by norm_num) mp width
  rw [dist_comm] at r
  exact (dist_triangle _ ((charts n).project z) _).trans ((add_le_add l r).trans_eq (by ring))

theorem uniform {ε : ℝ} (ep : 0 < ε) : ∃ δ > (0:ℝ), ∀ᶠ n in atTop,
    ∀ z ∈ inside n, ∀ w ∈ inside n, dist z w ≤ δ*n →
      dist ((charts n).project z) ((charts n).project w) < ε := by
  obtain ⟨m,mp,sm⟩ := fence_small 9 _ (half_pos ep)
  let t := 1/(m+1)
  have tp : 0 < t := by unfold t;positivity
  have ts : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have tiny : m*t ≤ 1 := by
    unfold t
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    linarith
  refine ⟨t/16,by positivity,?_⟩
  have high := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (160/t))
  filter_upwards [high,eventually_ge_atTop 4,mesh_small.eventually
    (gt_mem_nhds (show 0 < ε/36 by positivity))] with n enough big mesh z hz w hw near
  obtain ⟨x,hx,dx,ix⟩ := inset big hz
  obtain ⟨y,hy,dy,iy⟩ := inset big hw
  have rate : 160 ≤ (n:ℝ)*t := (div_le_iff₀ tp).mp enough
  rw [dist_comm] at dx iy
  have le := inner_close big hx hy mp tp ts tiny (by
    unfold lengthScale
    linarith only [dx,dy,near,rate,dist_triangle (center x) z w,dist_triangle (center x) w (center y)])
  let p := (charts n).project
  linarith only [ix,iy,le,mesh,sm,dist_triangle (p z) (p (center x)) (p (center y)),
    dist_triangle (p z) (p (center y)) (p w)]

#print axioms uniform
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
