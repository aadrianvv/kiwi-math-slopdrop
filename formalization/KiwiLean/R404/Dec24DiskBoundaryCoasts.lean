import KiwiLean.R404.Dec24PhysicalDiskCircles
import KiwiLean.R398.ArmDisk
/-! DGLZ §2.2 specifies the *boundary* of the discrete disk, not a
sandwich of the filled hexagonal domains. A finite set of hexagons
containing the origin, all its exposed edges within bounded radial error
of the circle, automatically satisfies the needed domain sandwich, without
a Jordan/regular-domain assumption. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Clock
open Set Filter MeasureTheory KiwiLean.R398.Arm
open scoped Topology
/-- Each outgoing edge of a boundary hexagon meets the designated loop.
We require only one point of that hexagon within the radial error bound.
In particular no choice of path parameterization is required. -/
structure BoundaryCircle (D:Set Site) (R C:ℝ) : Prop where
  sites_finite : D.Finite
  origin : (0:Site)∈D
  edge_near : ∀ x∈D,∀ y∉D,adjacent x y→
    ∃ z:ℂ,z∈KiwiLean.R398.Arm.tile x ∧ |‖z‖-R|≤C
theorem BoundaryCircle.coast_bound {D:Set Site}{R C:ℝ}(B:BoundaryCircle D R C){x:Site}
    (hc:x∈innerCoast D): R-(C+1)≤euclideanRadius x ∧ euclideanRadius x≤R+(C+1) := by
  obtain ⟨hx,y,e,yout⟩:=hc
  obtain ⟨z,tz,bd⟩:=B.edge_near x hx y yout e
  have v:|‖z‖-euclideanRadius x|≤1:=by
    simpa only [center_norm,←dist_eq_norm] using (abs_norm_sub_norm_le z (center x)).trans
      (show ‖z-center x‖≤1 by simpa only [dist_eq_norm] using tile_bound tz)
  obtain ⟨v1,v2⟩:=abs_le.mp v
  obtain ⟨b1,b2⟩:=abs_le.mp bd
  constructor <;> linarith only [v1,v2,b1,b2]

theorem BoundaryCircle.inner {D:Set Site}{R C:ℝ}(B:BoundaryCircle D R C){x:Site}
    (small:euclideanRadius x<R-(C+1)):x∈D := by
  by_contra outside
  let r:=euclideanRadius x
  have path:=disk_walk (r:=r) (by exact norm_nonneg _) (x:=x) (le_rfl:euclideanRadius x≤r)
  obtain ⟨y,coast,route⟩:=firstCoast (D:=D) B.origin path (Or.inl outside)
  have size:euclideanRadius y≤r:=route.target_mem.1
  exact small.not_ge (B.coast_bound coast).1.trans size

theorem BoundaryCircle.outer {D:Set Site}{R C:ℝ}(B:BoundaryCircle D R C){x:Site}
    (inside:x∈D):euclideanRadius x≤R+(C+1) := by
  classical
  let F:=B.sites_finite.toFinset
  have mem (y:Site) : y∈F↔y∈D:=Set.Finite.mem_toFinset _
  obtain ⟨s,inS,big⟩:=Finset.exists_max_image F euclideanRadius ⟨x,(mem _).mpr inside⟩
  obtain ⟨t,e,gt⟩:=outward s
  have ne:t∉D:=fun h=>gt.not_ge (big t ((mem t).mpr h))
  have shore:s∈innerCoast D:=⟨(mem _).mp inS,t,e,ne⟩
  exact (big x ((mem _).mpr inside)).trans (B.coast_bound shore).2

theorem disk_domains_of_boundary_circles {D:ℝ→Set Site}{C:ℝ}
    (circles:∀ᶠ R in atTop,BoundaryCircle (D R) R C) : DiskDomains D (C+2) where
  inner := circles.mono fun R B x hx=>B.inner (by linarith)
  outer := circles.mono fun R B x hx=>lt_of_le_of_lt (B.outer hx) (by linarith)
#print axioms disk_domains_of_boundary_circles
end KiwiLean.R404.Triangular.Clock
