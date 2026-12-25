import KiwiLean.R404.Dec25CorridorFaceCylinder
import KiwiLean.R404.Dec25CorridorPhysicalAxes
import KiwiLean.R404.TriangularSpatialRounding

/-! The two continua being digitized do not change with the mesh:
the closed rhombus in axial coordinates and the open Euclidean disk.
The arm ends are adjacent to the other side of a genuine hex face;
the colors in those neighboring hexes are irrelevant. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Metric Clock Nolin
open scoped Classical

def physicalHole (η:ℝ):Set GPSPlane.Plane:={z|‖nativeAxes z‖≤η}
def physicalDisk (ρ:ℝ):Set GPSPlane.Plane:=ball 0 ρ

theorem center_in_hole {R η:ℝ}(rp:0 < R)(nn:0≤η)(x:Site):
    scaled R x∈physicalHole η ↔ x∈boxAround 0 ⌊η*R⌋₊:=by
  change ‖nativeAxes (scaled R x)‖≤η ↔ latticeDist 0 x≤⌊η*R⌋₊
  rw [axes_scaled]
  have h : ((x.1:ℝ)/R,(x.2:ℝ)/R)=R⁻¹ • latticeCoordinates x:=by
    apply Prod.ext <;> simp [latticeCoordinates,div_eq_inv_mul]
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),norm_latticeCoordinates,
    ←div_eq_inv_mul,div_le_iff₀ rp]
  change ((siteRadius x:ℝ)≤η*R) ↔ siteRadius (x-0)≤⌊η*R⌋₊
  rw [sub_zero,Nat.le_floor_iff (mul_nonneg nn rp.le)]

theorem center_in_disk {R ρ:ℝ}(rp:0 < R)(x:Site):
    scaled R x∈physicalDisk ρ ↔ euclideanRadius x<ρ*R:=by
  change dist (scaled R x) 0 < ρ ↔ euclideanRadius x<ρ*R
  rw [dist_zero_right,scaled,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),←div_eq_inv_mul,div_lt_iff₀ rp]
  rfl

structure HexAnnularArms (R:ℝ)(I O:Set GPSPlane.Plane)(u:Config) where
  phase:Bool
  start:Fin 4→Site
  stop:Fin 4→Site
  inner:∀j,∃q,scaled R q∈I ∧ adjacent (start j) q
  outer:∀j,∃q,scaled R q∉O ∧ adjacent (stop j) q
  cyclic:StrictMono (fun j=>rimKey (latticeDist 0 (start 0)) (start j))
  path:∀j,latticeWalkGraph.Walk (start j) (stop j)
  simple:∀j,(path j).IsPath
  apart:Pairwise fun i j=>Disjoint {z:Site|z∈(path i).support} {z:Site|z∈(path j).support}
  covered:∀j z,z∈(path j).support → scaled R z∈O ∧ scaled R z∉I ∧ u z=parityColor phase j

private theorem root_layer {s:ℕ}{x:Site}
    (neighbor:∃q∈boxAround 0 s,adjacent x q)(notin:x∉boxAround 0 s):latticeDist 0 x=s+1:=by
  obtain ⟨q,hq,edge⟩:=neighbor
  have up:=(latticeDist_triangle 0 q x).trans
    (Nat.add_le_add (show latticeDist 0 q≤s from hq) (adjacent_latticeDist_le_one (adjacent_symm edge)))
  have low:¬latticeDist 0 x≤s:=notin
  omega

theorem fixed_physical_annulus {R η ρ:ℝ}(rp:0 < R)(ip:0≤η)(u:Config):
    Nonempty (HexAnnularArms R (physicalHole η) (physicalDisk ρ) u) ↔ u∈faceDisk (ρ*R) ⌊η*R⌋₊:=by
  constructor
  · rintro ⟨A⟩
    have inside(i):∃q∈boxAround 0 ⌊η*R⌋₊,adjacent (A.start i) q:=by
      obtain ⟨q,mem,edge⟩:=A.inner i
      exact ⟨q,(center_in_hole rp ip q).mp mem,edge⟩
    have r:=root_layer (inside 0) (fun mem=>(A.covered 0 _ (A.path 0).start_mem_support).2.1 ((center_in_hole rp ip _).mpr mem))
    refine ⟨⟨A.phase,A.start,A.stop,inside,?_,r ▸ A.cyclic,A.path,A.simple,A.apart,?_⟩⟩
    · intro i
      obtain ⟨q,hq,edge⟩:=A.outer i
      exact ⟨q,fun mem=>hq ((center_in_disk rp _).mpr mem),edge⟩
    intro i z wz
    obtain ⟨o,h,c⟩:=A.covered i z wz
    exact ⟨(center_in_disk rp _).mp o,fun mem=>h ((center_in_hole rp ip _).mpr mem),c⟩
  rintro ⟨A⟩
  have r:=root_layer (A.inner 0) (A.covered 0 _ (A.path 0).start_mem_support).2.1
  refine ⟨⟨A.phase,A.start,A.stop,?_,?_,r.symm ▸ A.cyclic,A.path,A.simple,A.apart,?_⟩⟩
  · intro i
    obtain ⟨q,mem,edge⟩:=A.inner i
    exact ⟨q,(center_in_hole rp ip q).mpr mem,edge⟩
  · intro i
    obtain ⟨q,mem,edge⟩:=A.outer i
    exact ⟨q,fun yes=>mem ((center_in_disk rp _).mp yes),edge⟩
  intro i z wz
  obtain ⟨o,h,c⟩:=A.covered i z wz
  exact ⟨(center_in_disk rp _).mpr o,fun mem=>h ((center_in_hole rp ip _).mp mem),c⟩

#print axioms fixed_physical_annulus
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
