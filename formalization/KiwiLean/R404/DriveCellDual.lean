import KiwiLean.R404.PivotalOpposition
import KiwiLean.R404.RingRoughWallAngles

/-! Hex with singleton sides at exposed midpoints. The complementary
sides are closed arcs, and paths ending on either of those sides
meet the requested boundary in genuinely exposed sites. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open PivotalAngle Boundary KS.Hex

namespace RimDuality
variable {V A B : Set Site} {E : Pointed V} {x y i j : Site}

theorem exact_hex (E : Pointed V) (sa : A ⊆ V) (sb : B ⊆ V)
    (cov : V ⊆ A ∪ B) (off : Disjoint A B)
    (start : Exposed V x i) (last : Exposed V y j)
    (ord : E.offset (middle x i) ≤ E.offset (middle y j)) :
    Walk A x y ↔
      ¬ straddles E B (E.offset (middle x i)) (E.offset (middle y j))
        (E.offset (middle y j)) (E.offset (middle x i)+2*π) := by
  constructor
  · intro p
    rintro ⟨u,v,q,⟨b,hb,hit⟩,⟨d,hd,endHit⟩⟩
    have subA := (capped_union start.adj last.adj p).trans (show unionTiles A ⊆
        closure (tileRegion V) by rw [← closure_tiles];exact closure_mono (tileRegion_mono sa))
    have subB : unionTiles B ⊆ closure (tileRegion V) := by
      rw [← closure_tiles]
      exact closure_mono (tileRegion_mono sb)
    have trace := chart_trace E subA subB (cap_off_union sb off start last p)
      (Peel.Banks.join_boundary start.adj last.adj p).symm (close_trace q hit endHit)
    rw [← E.edge_offset start.mem,← E.edge_offset last.mem,E.relative_edge,E.relative_edge,
      E.relative_edge,E.relative_edge] at trace
    exact opposed_traces hb.1 hb.2 hd.1 hd.2 trace
  intro no
  have turn : E.offset (middle y j) ≤ E.offset (middle x i)+2*π := by
    linarith only [E.offset_le (middle y j),E.offset_pos (middle x i)]
  obtain ⟨u,v,p,⟨a,ha,hit⟩,⟨c,hc,endHit⟩⟩ :=
    (chart_hex E cov le_rfl ord le_rfl turn).resolve_right no
  rw [le_antisymm ha.2 ha.1,E.edge_offset start.mem] at hit
  rw [le_antisymm hc.2 hc.1,E.edge_offset last.mem] at endHit
  rcases middle_only start.adj hit with rfl|rfl
  · rcases middle_only last.adj endHit with rfl|rfl
    · exact p
    exact (last.outside (sa p.target_mem)).elim
  exact (start.outside (sa p.1)).elim

#print axioms exact_hex

end RimDuality

end
end KiwiLean.R404.Triangular.Drive
