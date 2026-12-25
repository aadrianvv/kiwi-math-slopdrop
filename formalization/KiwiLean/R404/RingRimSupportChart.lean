import KiwiLean.R404.RingRimRoomRuns
import KiwiLean.R398.PeelTileHolder
import Mathlib.Analysis.Convex.Topology
/-! # The conformal support of digitized boundary rooms, including all filled holes
A supporting half-plane loses at most one normalized hexagon diameter, even
on the genuine outer bank. No bound on the physical diameter of the board.
The minor hypotheses on f hold for every oriented linear coordinate. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Metric Complex KiwiLean.R404.Triangular
def capTiles {V:Set Site} (D:DiskMap V) (E:Set ℂ) := roomHull (roomShadow V (D.map '' E))
theorem cap_tiles_contain {V:Set Site} (D:DiskMap V) {E:Set ℂ} (unit:E⊆closedBall 0 1) :
    E⊆D.project '' unionTiles (capTiles D E):=by
  intro z hz
  have near:=D.map_closure (unit hz)
  rw [closure_tiles] at near
  obtain ⟨x,vx,hit⟩:=mem_union.mp near
  exact ⟨_,mem_union.mpr ⟨x,source_subset_roomHull _ ⟨vx,_,⟨z,hz,rfl⟩,hit⟩,hit⟩,D.left (unit hz)⟩

theorem cap_support {V:Set Site} (D:DiskMap V) (dom:Domain V) {E:Set ℂ} (unit:E⊆closedBall 0 1)
    (f:ℂ→ℝ) (lip:∀x y,f x-f y≤dist x y) (conv:∀a:ℝ,Convex ℝ {z|f z≤a})
    {a:ℝ} (support:∀z∈E,a≤f z) {ξ:ℂ} (xi:‖ξ‖=1) (extreme:∀z∈closedBall (0:ℂ) 1,f ξ≤f z) :
    ∀z∈D.project '' unionTiles (capTiles D E),a-tileConstant*(radius V)^(-holder)≤f z:=by
  rintro _ ⟨z,mem,rfl⟩
  obtain ⟨x,hx,tilez⟩:=mem_union.mp mem
  let S:=roomShadow V (D.map '' E)
  have inside:=roomHull_inside dom (show S⊆V from inter_subset_left)
  have xv:x∈V:=inside hx
  have cl:=tile_subset_closure xv tilez
  let u:=D.project z
  have ud:u∈closedBall (0:ℂ) 1:=D.project_closure cl
  let F:=segment ℝ u ξ
  have xu:ξ∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.mpr xi.le
  have fit:F⊆closedBall (0:ℂ) 1:=(convex_closedBall (0:ℂ) 1).segment_subset ud xu
  have levels:F⊆{t:ℂ|f t≤f u}:=(conv (f u)).segment_subset (show f u≤f u from le_rfl) (show f ξ≤f u from extreme u ud)
  have maps:=D.regular.2
  rw [closure_ball _ one_ne_zero] at maps
  have conn:IsPreconnected (D.map '' F):=(convex_segment (𝕜:=ℝ) u ξ).isPreconnected.image _ (maps.mono fit)
  have start:x∈wholeShadow (D.map '' F):=⟨z,⟨u,left_mem_segment ℝ _ _,D.right cl⟩,tilez⟩
  have no:=D.boundary xi
  have exterior:D.map ξ∈unionTiles Vᶜ:=by rw [←outside_tiles];exact no
  obtain ⟨y,yo,ex⟩:=mem_union.mp exterior
  have stop:y∈wholeShadow (D.map '' F):=⟨D.map ξ,⟨ξ,right_mem_segment ℝ _ _,rfl⟩,ex⟩
  by_contra! miss
  apply escape_via_continuum dom (show S⊆V from inter_subset_left) conn _ start ⟨y,yo,stop⟩ hx
  apply disjoint_left.mpr
  rintro j ⟨_,⟨v,vf,rfl⟩,hv⟩ ⟨jv,_,⟨k,ke,rfl⟩,hk⟩
  have gap:=D.power_mesh j jv _ hk _ hv
  rw [D.left (unit ke),D.left (fit vf)] at gap
  have loc:f v≤f u:=levels vf
  have key:=lip k v
  change f u<a-tileConstant*(radius V)^(-holder) at miss
  linarith only [key,gap,loc,miss,support k ke]

#print axioms cap_tiles_contain
#print axioms cap_support
end KiwiLean.R398.Arm.Transform.Stop.Peel
