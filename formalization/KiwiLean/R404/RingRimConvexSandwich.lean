import KiwiLean.R404.RingRimSupportChart
import KiwiLean.R404.RingRimConvexEscape
/-! # Uniform whole-hexagon sandwich for every convex boundary observation room
A true, hole-free, boundary-attached observation domain, digitized on any rough
ambient board, lies within one INVERSE-chart hexagon diameter of the prescribed
convex room. Holds for all convex rooms simultaneously, including moving caps.
The ambient board is not assumed to be physically bounded in normalized units. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Metric Complex KiwiLean.R404.Triangular KiwiLean.R404.RingTransfer
theorem true_convex_cap_sandwich {V:Set Site} (D:DiskMap V) (dom:Domain V) {E:Set ℂ}
    (cv:Convex ℝ E) (unit:E⊆closedBall (0:ℂ) 1) :
    E⊆D.project '' unionTiles (capTiles D E) ∧
    D.project '' unionTiles (capTiles D E) ⊆cthickening (tileConstant*(radius V)^(-holder)) E := by
  refine ⟨cap_tiles_contain D unit,?_⟩
  rintro _ ⟨z,mem,rfl⟩
  obtain ⟨x,hx,tilez⟩:=mem_union.mp mem
  let S:=roomShadow V (D.map '' E)
  have inside:=roomHull_inside dom (show S⊆V from inter_subset_left)
  have cl:=tile_subset_closure (inside hx) tilez
  let u:=D.project z
  have ud:u∈closedBall (0:ℂ) 1:=D.project_closure cl
  let e:=tileConstant*(radius V)^(-holder)
  by_contra miss
  obtain ⟨ξ,xi,fit,free⟩:=rim_convex_escape (cv.cthickening e) isClosed_cthickening ud miss
  let F:=segment ℝ u ξ
  have cont:=D.regular.2
  rw [closure_ball _ one_ne_zero] at cont
  have conn:IsPreconnected (D.map '' F):=(convex_segment (𝕜:=ℝ) u ξ).isPreconnected.image _ (cont.mono fit)
  have start:x∈wholeShadow (D.map '' F):=⟨z,⟨u,left_mem_segment ℝ _ _,D.right cl⟩,tilez⟩
  have exterior:D.map ξ∈unionTiles Vᶜ:=by rw [←outside_tiles];exact D.boundary xi
  obtain ⟨y,yo,ex⟩:=mem_union.mp exterior
  have stop:y∈wholeShadow (D.map '' F):=⟨D.map ξ,⟨ξ,right_mem_segment ℝ _ _,rfl⟩,ex⟩
  apply escape_via_continuum dom (show S⊆V from inter_subset_left) conn _ start ⟨y,yo,stop⟩ hx
  apply disjoint_left.mpr
  rintro j ⟨_,⟨v,vf,rfl⟩,hv⟩ ⟨jv,_,⟨k,ke,rfl⟩,hk⟩
  have gap:=D.power_mesh j jv _ hv _ hk
  rw [D.left (fit vf),D.left (unit ke)] at gap
  exact disjoint_left.mp free vf (Metric.mem_cthickening_of_dist_le v k e E ke gap)
#print axioms true_convex_cap_sandwich
end KiwiLean.R398.Arm.Transform.Stop.Peel
