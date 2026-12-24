import KiwiLean.R404.PivotalDuality

/-! # Opposition between midpoint and closed-side walks

Only the white trace must be extended to midpoints. The second walk
can meet its closed boundary arcs at arbitrary points of the tiles.
All of the first trace, including its two caps, avoids the union of
the opposite color's closed tiles. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary Banks KS.Hex
open scoped Topology

variable {V A B : Set Site} {D : Pointed V} {x y i j : Site}

theorem close_trace (path : Walk B x y) {a b : ℂ} (ha : a ∈ tile x) (hb : b ∈ tile y) :
    JoinedIn (unionTiles B) a b := by
  have sub : tileRegion B ⊆ unionTiles B := interior_subset
  have start := join_spoke path.1 ha sub (mem_union.mpr ⟨_,path.1,ha⟩)
  have last := join_spoke path.target_mem hb sub (mem_union.mpr ⟨_,path.target_mem,hb⟩)
  exact (start.symm.trans ((join_walk path).mono sub)).trans last

theorem cap_off_union (sub : B ⊆ V) (off : Disjoint A B)
    (start : Exposed V x i) (last : Exposed V y j) (path : Walk A x y) :
    Disjoint (capped A (middle x i) (middle y j)) (unionTiles B) := by
  apply Set.disjoint_left.mpr
  intro z hz h
  obtain ⟨w,hw,hit⟩ := mem_union.mp h
  have no : w ∉ A := fun hA => Set.disjoint_left.mp off hA hw
  rcases hz with inside|ends
  · exact tile_outside no hit inside
  rcases ends with rfl|e
  · rcases middle_only start.adj hit with rfl|rfl
    · exact no path.1
    exact start.outside (sub hw)
  rw [mem_singleton_iff.mp e] at hit
  rcases middle_only last.adj hit with rfl|rfl
  · exact no path.target_mem
  exact last.outside (sub hw)

theorem opposed (sa : A ⊆ V) (sb : B ⊆ V) (off : Disjoint A B) {z : Triple}
    (start : Exposed V x i) (last : Exposed V y j)
    (left : D.offset (middle x i) < z 0) (right : D.offset (middle y j) ∈ Ioo (z 1) (z 2))
    (white : Walk A x y) (black : straddles D B (z 0) (z 1) (z 2) (2*π)) : False := by
  obtain ⟨u,v,path,⟨b,hb,hit⟩,⟨d,hd,endHit⟩⟩ := black
  have subA := (capped_union start.adj last.adj white).trans (show unionTiles A ⊆
      closure (tileRegion V) by rw [← closure_tiles];exact closure_mono (tileRegion_mono sa))
  have subB : unionTiles B ⊆ closure (tileRegion V) := by
    rw [← closure_tiles]
    exact closure_mono (tileRegion_mono sb)
  have trace := chart_trace D subA subB (cap_off_union sb off start last white)
    (join_boundary start.adj last.adj white).symm (close_trace path hit endHit)
  rw [← D.edge_offset start.mem,← D.edge_offset last.mem,D.relative_edge,D.relative_edge,
    D.relative_edge,D.relative_edge] at trace
  exact opposed_traces (left.le.trans hb.1) (hb.2.trans right.1.le) (right.2.le.trans hd.1)
    (by linarith only [hd.2,D.offset_pos (middle x i)]) trace

#print axioms opposed
end KiwiLean.R404.Triangular.PivotalAngle
