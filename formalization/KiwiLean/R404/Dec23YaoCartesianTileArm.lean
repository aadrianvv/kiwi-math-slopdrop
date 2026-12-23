import KiwiLean.R404.Dec23YaoMarkOrder
import KiwiLean.R404.Dec23ClockDiskCore

/-! A literal fixed-inner Cartesian *boundary-tile* alternating arm event.
This lemma does not identify a center-only arm convention with the tile
convention. It derives the positive lower from the disk limit using genuine
unit-square marks, the original four disjoint colored paths, and no
assumed shape universality. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Yao
open Set Filter Real MeasureTheory Relation Function KiwiLean.R398.Arm Clock
open scoped ENNReal Classical Topology

structure CartesianTileThreads (w : Config) (R : ℝ) where
  start : Fin 4 → Site
  mark : Fin 4 → ℂ
  inner : ∀ i, mark i ∈ tile (start i) ∧ square (mark i) = 1
  order : ∃ t : Fin 4 → ℝ, StrictMono t ∧ t 3 < t 0 + 2*π ∧
    ∀ i, ∃ r : ℝ, 0<r ∧ mark i = (r:ℂ)*Complex.exp (Complex.I*(t i:ℂ))
  first : Bool
  region : Fin 4 → Set Site
  disjoint : Pairwise (Disjoint on region)
  colored : ∀ i, ∀ x∈region i, x∈exterior 1 ∧ euclideanRadius x < 2*R+2 ∧ w x=parityColor first i
  reaches : ∀ i, ∃ y∈rim R,Walk (region i) (start i) y

def cartesianTileArm (R : ℝ) : Set Config := {w | Nonempty (CartesianTileThreads w R)}

theorem disk_to_cartesian_tile {R : ℝ} (hR : 1≤R) :
    alternating (diskExit (2*R)) ⊆ cartesianTileArm R := by
  rintro w ⟨A⟩
  have localized (i:Fin 4) : ∃ y∈rim R,Walk (A.region i ∩ {z | euclideanRadius z < 2*R+2}) (neighbor (A.direction i)) y := by
    obtain ⟨t,ht,walk⟩ := A.reaches i
    obtain ⟨y,hy,short⟩ := short_path (by linarith only [hR]:0≤2*R) (fun _ z=>z) (neighbor_near _) walk ht
    exact hit_rim ((square_le_norm _).trans ((center_norm _).trans_le ((neighbor_near _).trans hR))) short ((exterior_sandwich R).1 hy)
  refine ⟨⟨fun i=>neighbor (A.direction i),fun i=>radialMark (A.direction i),
    fun i=>⟨radialMark_tile _,radialMark_square _⟩,?_,A.first,
    fun i=>A.region i∩{z|euclideanRadius z<2*R+2},?_,?_,localized⟩⟩
  · refine ⟨theta∘A.direction,theta_strict.comp A.ordered,?_,fun i=>mark_angle _⟩
    have low := (theta_range (A.direction 0)).1
    have high := (theta_range (A.direction 3)).2
    change theta (A.direction 3) < theta (A.direction 0) + 2*π
    exact lt_of_lt_of_le high (by linarith only [low])
  · intro i j ne
    exact (A.disjoint ne).mono inter_subset_left inter_subset_left
  · intro i x hx
    obtain ⟨nz,col⟩:=A.colored i x hx.1
    exact ⟨nonzero_exterior_one nz,hx.2,col⟩

theorem critical_cartesian_tile_lower {T:ℝ→Set Site}{C d:ℝ}(disk:DiskInput T C d):
    ∃a:ℝ,0<a ∧ ∀ᶠ R:ℝ in atTop,a≤R^(5/4:ℝ)*(siteLaw critical).real (cartesianTileArm R):=by
  have lim:=disk.center.dilate (b:=2) (by norm_num)
  have ap:0<d/(2:ℝ)^(5/4:ℝ):=by positivity [disk.positive]
  refine ⟨(d/(2:ℝ)^(5/4:ℝ))/2,half_pos ap,?_⟩
  filter_upwards [lim.eventually (eventually_gt_nhds (half_lt_self ap)),eventually_ge_atTop (1:ℝ)] with R bound hR
  rw [mul_comm]
  exact bound.le.trans (mul_le_mul_of_nonneg_right
    (measureReal_mono (μ:=siteLaw critical) (disk_to_cartesian_tile hR) (measure_ne_top _ _))
    (Real.rpow_nonneg (zero_le_one.trans hR) _))

#print axioms disk_to_cartesian_tile
#print axioms critical_cartesian_tile_lower
end KiwiLean.R404.Triangular.Yao
