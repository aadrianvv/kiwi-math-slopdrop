import KiwiLean.R404.Dec24GPSPairedProbes
import KiwiLean.R404.Dec23EuclideanMaxRadius

/-! Geometric buffer selection by the *actual* lattice distance of
two observed particles, not by their coarse grid indices. Arbitrarily
rounded boxes in a common concentric observation window are allowed. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Real Metric KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R404.Triangular.RecordCross
variable {c : ℝ} {o : ℂ} {B : ℝ}

theorem centered_seed_offset {U : Set Site} (x : AreaProbe c U) :
    dist (center x.site) (center x.center)≤x.scale := by
  rw [gps_center_distance,show x.site-x.center=x.offset by dsimp [AreaProbe.site];abel]
  exact x.close

theorem disk_buffer_interior (q : Site) {r : ℝ}
    (room : dist (center q) o + r ≤ B) : disk r ⊆ translatedRegion q (gpsCenterDisk o B) := by
  intro u hu
  have E := dist_triangle (center (q+u)) (center q) o
  rw [gps_center_distance (q+u) q,show q+u-q=u by abel] at E
  change dist (center (q+u)) o ≤ B
  linarith only [E, room,show euclideanRadius u≤r from hu]

theorem disjoint_spatial_buffers {q y : Site} {r : ℝ} (sep : 2*r < dist (center y) (center q)) :
    Disjoint (disk r) (spatialTarget (y-q) (disk r)) := by
  rw [Set.disjoint_left]
  rintro h hh ⟨v,hv,rfl⟩
  have D:= dist_triangle (center y) (center (y+v)) (center q)
  rw [dist_comm (center y) (center (y+v)),gps_center_distance (y+v) y,
    gps_center_distance (y+v) q,show y+v-y=v by abel,show y+v-q=(y-q)+v by abel] at D
  have e : euclideanRadius v≤r:=hv
  have f : euclideanRadius ((y-q)+v)≤r:=hh
  linarith only [D,e,f,sep]

theorem separated_buffer_by_actual_particles (x y : AreaProbe c (gpsCenterDisk o B))
    (sx : dist (center x.site) o≤B/4) (sy : dist (center y.site) o≤B/4)
    (same : y.scale=x.scale)
    (far : 30000*x.scale < (latticeDist x.site y.site:ℝ)) :
    let d:=(latticeDist x.site y.site:ℝ)/16
    1604*x.scale≤d ∧ 1604*y.scale≤d ∧
      disk d ⊆ translatedRegion x.center (gpsCenterDisk o B) ∧
      disk d ⊆ translatedRegion y.center (gpsCenterDisk o B) ∧
      Disjoint (disk d) (spatialTarget (y.center-x.center) (disk d)) := by
  let d:=(latticeDist x.site y.site:ℝ)
  have dn : 0≤d:=Nat.cast_nonneg _
  have small : d≤2*dist (center y.site) (center x.site) := by
    rw [gps_center_distance];exact latticeRadius_le_twice_euclidean _
  have total:=dist_triangle (center y.site) o (center x.site)
  rw [dist_comm o (center x.site)] at total
  have dx:=centered_seed_offset x
  have dy:=centered_seed_offset y
  have cx:=dist_triangle (center x.center) (center x.site) o
  have cy:=dist_triangle (center y.center) (center y.site) o
  rw [dist_comm (center x.center) (center x.site)] at cx
  rw [dist_comm (center y.center) (center y.site)] at cy
  have d1 := dist_triangle (center y.site) (center y.center) (center x.site)
  have d2 := dist_triangle (center y.center) (center x.center) (center x.site)
  rw [dist_comm (center x.center) (center x.site)] at d2
  change 30000*x.scale < d at far
  dsimp only
  change 1604*x.scale≤d/16 ∧ 1604*y.scale≤d/16 ∧ _
  refine ⟨by linarith, by linarith, disk_buffer_interior _ (by
    linarith only [cx,dx,sx,small,total,sy,far,dn]), disk_buffer_interior _ (by
    linarith only [cy,dy,sy,small,total,sx,far,dn,same]),disjoint_spatial_buffers (by
    linarith only [d1,d2,dx,dy,small,far,same,dn])⟩

#print axioms separated_buffer_by_actual_particles
end KiwiLean.R404.GPSOccupation
end
