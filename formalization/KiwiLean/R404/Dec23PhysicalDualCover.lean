import KiwiLean.R404.Dec23ChartClosedHex
import KiwiLean.R404.Dec23GPSLocalTileFacts
import KiwiLean.R404.Dec23GPSPhysicalGuardMetric
import KiwiLean.R398.Dec23CriticalColorReversal
/-! Closed Voronoi mosaics cover the plane including every boundary tie.
Universal continuum Hex therefore applies to the actual physical states. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Real Metric GPSQuad SquareDuality
open scoped ENNReal Topology

theorem actual_tile_cover {R:ℝ}(rp:0<R)(z:Plane):∃i:Site,z∈tile R i:=by
  let K:=closedBall z (dist z (scaled R 0))
  let S:Set Site:={i|scaled R i∈K}
  have finite:S.Finite:=((exact_local_tiles rp).finite K (isCompact_closedBall _ _)).subset
    (fun i hi=>⟨scaled R i,hi,center_mem_tile _ _⟩)
  have zero:(0:Site)∈S:=by change dist (scaled R 0) z≤dist z (scaled R 0);rw [dist_comm]
  obtain ⟨i,hi,least⟩:=Set.exists_min_image S (fun j=>dist z (scaled R j)) finite ⟨0,zero⟩
  refine ⟨i,?_⟩
  intro j
  by_cases mem:j∈S
  · exact least j mem
  · have far:dist z (scaled R 0)<dist z (scaled R j):=by
      change ¬dist (scaled R j) z≤dist z (scaled R 0) at mem
      simpa only [dist_comm (scaled R j) z] using lt_of_not_ge mem
    exact (least 0 zero).trans far.le

theorem physical_dual_cover {R:ℝ}(rp:0<R)(Q:Quad Plane)(w:Config):
    crossed (region R w) Q ∨ crossed (region R (KiwiLean.R398.flipColors w)) (perpendicular Q):=by
  apply chart_closed_hex Q ((exact_local_tiles rp).closed_tiles w) ((exact_local_tiles rp).closed_tiles (KiwiLean.R398.flipColors w))
  intro z _
  obtain ⟨i,hit⟩:=actual_tile_cover rp z
  cases h:w i with
  | false=>exact Or.inr (mem_iUnion₂.mpr ⟨i,by change (!w i)=true;simp [h],hit⟩)
  | true=>exact Or.inl (mem_iUnion₂.mpr ⟨i,h,hit⟩)

#print axioms actual_tile_cover
#print axioms physical_dual_cover
end KiwiLean.R404.Triangular.GPSPlane