import KiwiLean.R404.Dec26TileFootprintBag
import KiwiLean.R404.Dec25CorridorTerminalGauge
import KiwiLean.R404.Dec23GPSLocalTileFacts

/-! Literal triangular Voronoi hexagons in the Cartesian supremum
plane used for Section 7; this is not the L-infinity axial norm. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Metric TopologicalSpace RimRead.CCKRoom
open scoped ENNReal Classical

def cart (z:Plane):ℝ×ℝ:=(z 0,z 1)
theorem cart_bound (x y:Plane):dist (cart x) (cart y)≤dist x y:=by
  rw [Prod.dist_eq]
  exact max_le (PiLp.dist_apply_le x y 0) (PiLp.dist_apply_le x y 1)
theorem cart_cont:Continuous cart:=by
  exact (LipschitzWith.of_dist_le_mul (K:=1) (fun x y=>by simpa only [NNReal.coe_one,one_mul] using cart_bound x y)).continuous
theorem cart_scaled (R:ℝ)(i:Site):cart (scaled R i)=cartCenter R i:=by
  apply Prod.ext
  · change R⁻¹*((i.1:ℝ)+i.2/2)=((i.1:ℝ)+i.2/2)/R
    simp only [div_eq_mul_inv]; ring
  · change R⁻¹*(Real.sqrt 3*(i.2:ℝ)/2)=(Real.sqrt 3*(i.2:ℝ)/2)/R
    simp only [div_eq_mul_inv]; ring
def cartTile (R:ℝ)(i:Site):Set (ℝ×ℝ):=cart '' tile R i
theorem cart_tile_center (R:ℝ)(i:Site):cartCenter R i∈cartTile R i:=
  ⟨scaled R i,center_mem_tile _ _,cart_scaled ..⟩
theorem cart_tile_compact {R:ℝ}(p:0<R)(i:Site):IsCompact (cartTile R i):=
  (tile_compact p i).image cart_cont
theorem cart_tile_close {R:ℝ}(p:0<R)(i:Site)(u:ℝ×ℝ)(hu:u∈cartTile R i):
    dist u (cartCenter R i)≤(2/3:ℝ)*R⁻¹:=by
  rcases hu with ⟨z,hz,rfl⟩
  rw [←cart_scaled]
  exact (cart_bound ..).trans (dist_to_equilateralVoronoi_center_le p hz)

abbrev realTileBag {R:ℝ}(p:0<R)(W:Set Site)(fw:W.Finite)(d:ℝ):=
  tileCutBag (cartTile R) W fw (cart_tile_compact p) (fun i=>⟨cartCenter R i,cart_tile_center R i⟩) d
abbrev realRetainedCenters (R:ℝ)(W:Set Site)(fw:W.Finite)(d:ℝ):=
  centerBagFromTileCutoff (cartCenter R) (cartTile R) W fw d

theorem literal_pairing {R:ℝ}(p:0<R)(W:Set Site)(fw:W.Finite)(d:ℝ):
    edist (realRetainedCenters R W fw d) (realTileBag p W fw d)≤ENNReal.ofReal ((2/3:ℝ)*R⁻¹):=
  same_id_bag_distance (cartCenter R) (cartTile R) W fw (cart_tile_center R)
    (cart_tile_compact p) d (by positivity) (cart_tile_close p)

#print axioms cart_tile_close
#print axioms literal_pairing
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
