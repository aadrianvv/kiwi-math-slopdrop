import KiwiLean.R398.CardyCoreScale

/-!
# Physical image and buffer at every evaluation point

The full closed disk, after a single radial shrinkage, is carried
to the core with room for the Cauchy circle at the physical scale.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Budget

variable {ξ m : ℝ} (q : Budget ξ m)

include q

theorem mp : 0 < m := zero_lt_one.trans_le q.one
theorem dp : 0 < shrinkage ξ m := rpow_pos_of_pos q.mp _
theorem sp : 0 < inset ξ m := rpow_pos_of_pos q.mp _
theorem rp : 0 < sample ξ m := rpow_pos_of_pos q.mp _
theorem depth_pos : 0 < physical ξ m := rpow_pos_of_pos q.mp _

theorem side_le : sidePower ξ ≤ margin ξ :=
  mul_le_of_le_one_right (margin_pos q.pos).le q.sub

theorem inner_le : innerPower ξ ≤ sidePower ξ :=
  (mul_le_of_le_one_right (inset_pos q.pos).le q.sub).trans (half_le_self (side_pos q.pos).le)

theorem shrink_le : shrinkage ξ m ≤ inset ξ m :=
  power_compare q.one ((half_le_self (side_pos q.pos).le).trans q.side_le)

theorem shrink_tiny : shrinkage ξ m ≤ 1/10000 := q.shrink_le.trans q.tiny

theorem shrink_one : shrinkage ξ m ≤ 1 := q.shrink_tiny.trans (by norm_num)
theorem inset_one : inset ξ m ≤ 1 := q.tiny.trans (by norm_num)

theorem sample_le : 15 * sample ξ m ≤ 100 * physical ξ m := by
  linarith only [q.sample_large,q.sample_small]

end Budget

variable {V : Set Site} {ξ : ℝ} {w : ℂ}

def zone (D : Pointed V) (ξ : ℝ) := core D.toDiskMap (shrinkage ξ (radius V))

def rotateIn (D : Pointed V) (ξ : ℝ) (w : ℂ) :=
  D.d * (↑(1-shrinkage ξ (radius V):ℝ) * w)

def spot (D : Pointed V) (ξ : ℝ) (w : ℂ) := D.map (rotateIn D ξ w)

variable (D : Pointed V) (q : Budget ξ (radius V))

include q

theorem zone_upper : zone D ξ ⊆ ball (0:ℂ) (outer ξ (radius V)) := by
  intro z hz
  rw [mem_ball,dist_zero_right]
  exact (core_upper D.toDiskMap q.dp hz).trans_lt q.upper

theorem zone_lower {z : ℂ} (hz : z ∈ zone D ξ) :
    100 * physical ξ (radius V) ≤ clearance V z :=
  q.lower.trans (core_lower D.toDiskMap q.dp hz)

theorem rotate_bound (hw : w ∈ closedBall (0:ℂ) 1) :
    ‖rotateIn D ξ w‖ ≤ 1-shrinkage ξ (radius V) := by
  rw [mem_closedBall,dist_zero_right] at hw
  rw [rotateIn,norm_mul,D.unit,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr q.shrink_one)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr q.shrink_one) hw

theorem rotate_in (hw : w ∈ closedBall (0:ℂ) 1) : rotateIn D ξ w ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right]
  exact (rotate_bound D q hw).trans_lt (sub_lt_self _ q.dp)

theorem spot_in (hw : w ∈ closedBall (0:ℂ) 1) : spot D ξ w ∈ tileRegion V :=
  D.into (rotate_in D q hw)

theorem spot_project (hw : w ∈ closedBall (0:ℂ) 1) : D.project (spot D ξ w) = rotateIn D ξ w :=
  D.left (ball_subset_closedBall (rotate_in D q hw))

theorem spot_read (hw : w ∈ closedBall (0:ℂ) 1) :
    D.relative (spot D ξ w) = ↑(1-shrinkage ξ (radius V):ℝ) * w := by
  rw [Pointed.relative,spot_project D q hw,rotateIn,inv_mul_cancel_left₀ D.nz]

theorem spot_deep (hw : w ∈ closedBall (0:ℂ) 1) :
    shrinkage ξ (radius V) ≤ D.toDiskMap.depth (spot D ξ w) := by
  rw [DiskMap.depth,spot_project D q hw]
  linarith only [rotate_bound D q hw]

theorem spot_zone (hw : w ∈ closedBall (0:ℂ) 1) : spot D ξ w ∈ zone D ξ :=
  ⟨spot_in D q hw,(half_lt_self q.dp).trans_le (spot_deep D q hw)⟩

theorem spot_circle (hw : w ∈ closedBall (0:ℂ) 1) :
    closedBall (spot D ξ w) (sample ξ (radius V)) ⊆ zone D ξ :=
  core_room D.toDiskMap q.dp (spot_in D q hw) (spot_deep D q hw)
    (q.sample_le.trans (zone_lower D q (spot_zone D q hw)))

theorem spot_regular : DifferentiableOn ℂ (spot D ξ) (closedBall 0 1) :=
  D.regular.1.comp (show DifferentiableOn ℂ (rotateIn D ξ) (closedBall 0 1) by
    unfold rotateIn;fun_prop) (fun _ hw => rotate_in D q hw)

theorem spot_near (hw : w ∈ closedBall (0:ℂ) 1) :
    dist (D.relative (spot D ξ w)) w ≤ shrinkage ξ (radius V) := by
  rw [spot_read D q hw,dist_eq_norm,Complex.ofReal_sub,Complex.ofReal_one,
    show (1-(shrinkage ξ (radius V):ℂ))*w-w = -(shrinkage ξ (radius V):ℂ)*w by ring,
    norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos q.dp]
  rw [mem_closedBall,dist_zero_right] at hw
  exact mul_le_of_le_one_right q.dp.le hw

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
