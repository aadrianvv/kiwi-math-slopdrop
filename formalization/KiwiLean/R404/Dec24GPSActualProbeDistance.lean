import KiwiLean.R404.Dec24GPSParticleBuffers

/-! Sufficient separation for the two resampling comparisons, measured
in the real distance between the original lattice particles. A remote
coarse hit uses a whole block, not just its central site. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Real Metric KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R404.Triangular.RecordCross
variable {c : ℝ} {U : Set Site}

theorem away_by_particle_distance (x y : AreaProbe c U)
    (h : 2*(x.scale+101*y.scale+2*((x.b*1024^x.m)*4^x.j:ℕ)) <
      (latticeDist x.site y.site:ℝ)) : x.Away y.block := by
  apply Set.disjoint_left.mpr
  intro v hv hb
  obtain ⟨u,hu,eq⟩:=hv
  change y.center+u=x.center+v at eq
  have sm : (siteRadius v:ℝ)≤((x.b*1024^x.m)*4^x.j:ℕ) := by
    exact_mod_cast mem_boxAround_zero.mp hb
  have sv := euclideanRadius_le_lattice v
  have su : euclideanRadius u≤100*y.scale:=hu
  have du := dist_triangle (center y.site) (center y.center) (center x.site)
  have dv := dist_triangle (center y.center) (center (y.center+u)) (center x.site)
  have dw := dist_triangle (center (x.center+v)) (center x.center) (center x.site)
  rw [dist_comm (center y.center) (center (y.center+u)),gps_center_distance (y.center+u) y.center,
      show y.center+u-y.center=u by abel,eq] at dv
  rw [gps_center_distance (x.center+v) x.center,show x.center+v-x.center=v by abel,
      dist_comm (center x.center) (center x.site)] at dw
  have dsmall : (latticeDist x.site y.site:ℝ)≤2*dist (center y.site) (center x.site):=by
    rw [gps_center_distance];exact latticeRadius_le_twice_euclidean _
  linarith only [h,sm,sv,su,du,dv,dw,dsmall,centered_seed_offset x,centered_seed_offset y]

#print axioms away_by_particle_distance
end KiwiLean.R404.GPSOccupation
end
