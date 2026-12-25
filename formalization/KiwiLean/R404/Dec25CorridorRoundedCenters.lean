import KiwiLean.R404.TriangularSpatialRounding
import KiwiLean.R404.Dec23EuclideanMaxRadius

/-! The cell-integral center at scale floor(γR)+1 and the ordinary
fixed-plane center γy rounded at mesh R differ by at most two sites
plus the sup norm of y, uniformly over all real positive meshes. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter
open scoped Topology

private theorem floor_slip {u v c:ℝ}(du:|u-v|≤c):|(⌊u⌋:ℝ)-(⌊v⌋:ℝ)|≤c+1:=by
  rw [abs_le] at du ⊢
  constructor <;> linarith only [du.1,du.2,Int.floor_le u,Int.floor_le v,Int.lt_floor_add_one u,Int.lt_floor_add_one v]

theorem rounded_center_slip (γ R:ℝ)(gp:0≤γ)(rp:0≤R)(y:ℝ×ℝ) :
    (latticeDist (latticeFloorSite (⌊γ*R⌋₊+1:ℝ) y)
      (latticeFloorSite R (γ • y)):ℝ)≤‖y‖+1 :=by
  let k:ℝ:=⌊γ*R⌋₊+1
  have sm:|k-γ*R|≤1:=by
    rw [abs_le]
    dsimp [k]
    constructor <;> linarith only [Nat.floor_le (mul_nonneg gp rp),Nat.lt_floor_add_one (γ*R)]
  have axis (x:ℝ): |(⌊k*x⌋:ℝ)-(⌊R*(γ*x)⌋:ℝ)|≤|x|+1:=by
    apply floor_slip
    rw [show k*x-R*(γ*x)=(k-γ*R)*x by ring,abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right sm (abs_nonneg x)
  rw [←dist_latticeCoordinates,Prod.dist_eq,Prod.norm_def]
  simp only [Real.norm_eq_abs]
  apply max_le
  · exact (axis y.1).trans (add_le_add (le_max_left _ _) le_rfl)
  exact (axis y.2).trans (add_le_add (le_max_right _ _) le_rfl)

theorem euclidean_slide {a b:Site}:euclideanRadius (b-a)≤2*(latticeDist a b:ℝ):=by
  exact euclideanRadius_le_two_siteRadius _

#print axioms rounded_center_slip
#print axioms euclidean_slide
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end

