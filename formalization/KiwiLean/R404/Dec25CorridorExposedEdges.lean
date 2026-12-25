import KiwiLean.R404.Dec23GPSLocalTileFacts
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Convex.Topology

/-! Every exposed center/dual side of a digitized open polygon lies
within two lattice meshes of its actual topological boundary.
No smoothness of that boundary is needed for this directed bound. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Metric
open scoped Topology

private theorem frontier_in_ball {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {U:Set E}(op:IsOpen U){x y:E}(inside:x∈U)(outside:y∉U) :
    ∃p∈frontier U,dist p x≤dist x y:=by
  let C:=closedBall x (dist x y)
  have xc:x∈C:=mem_closedBall_self dist_nonneg
  have yc:y∈C:=by simpa only [C,mem_closedBall,dist_comm y x] using (le_refl (dist x y))
  by_contra! none
  have dis:Disjoint (frontier U) C:=disjoint_left.mpr (fun z hz hc=>(none z hz).not_ge hc)
  let _ : PreconnectedSpace C:=isPreconnected_iff_preconnectedSpace.mp (convex_closedBall x _).isPreconnected
  have cl:=isClopen_preimage_val op dis
  have all:=cl.eq_univ ⟨⟨x,xc⟩,inside⟩
  have yes:(⟨y,yc⟩:C)∈Subtype.val ⁻¹' U:=by rw [all];exact mem_univ _
  exact outside yes

theorem exposed_hex_near_frontier {R:ℝ}(rp:0<R){U:Set Plane}(op:IsOpen U)
    {i j:Site}(step:adjacent i j)(a:scaled R i∈U)(b:scaled R j∉U)
    {z:Plane}(hz:z∈tile R i): ∃w∈frontier U,dist z w≤(5/3:ℝ)/R:=by
  obtain ⟨w,hw,gap⟩:=frontier_in_ball op a b
  rw [dist_comm (scaled R i) (scaled R j),dist_scaled_eq rp,euclideanRadius_sub_of_adjacent step,one_div] at gap
  have near:=dist_to_equilateralVoronoi_center_le rp hz
  have tri:=dist_triangle z (scaled R i) w
  rw [dist_comm (scaled R i) w] at tri
  refine ⟨w,hw,?_⟩
  rw [div_eq_mul_inv]
  linarith only [tri,near,gap]
#print axioms exposed_hex_near_frontier
end KiwiLean.R404.Triangular.GPSPlane
end


