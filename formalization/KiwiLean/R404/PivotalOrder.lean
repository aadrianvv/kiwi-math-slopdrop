import KiwiLean.R404.PivotalRimWalk
import KiwiLean.R404.PivotalOpposition

/-! # The angular order respects the lattice rim

If four chart contacts alternate on the circle, the two pairs cannot
have disjoint rim connections. This argument works for either corners
or edge midpoints as long as all four contacts are distinct. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary Banks KS.Hex Nolin Nolin.Gates
open scoped Topology

variable {V A B : Set Site}

theorem end_cap {a b : ℂ} {x y : Site} (p : Walk A x y) (l : a ∈ tile x) (r : b ∈ tile y) :
    JoinedIn (capped A a b) a b ∧ capped A a b ⊆ unionTiles A := by
  have sub : tileRegion A ⊆ capped A a b := subset_union_left
  have first := join_spoke p.1 l sub (Or.inr (by simp))
  have last := join_spoke p.target_mem r sub (Or.inr (by simp))
  refine ⟨(first.symm.trans ((join_walk p).mono sub)).trans last,?_⟩
  rintro _ (h|e)
  · exact interior_subset h
  rcases e with rfl|e
  · exact mem_union.mpr ⟨_,p.1,l⟩
  rw [mem_singleton_iff.mp e]
  exact mem_union.mpr ⟨_,p.target_mem,r⟩

theorem caps_apart {a b c d : ℂ} (off : Disjoint A B)
    (u : capped A a c ⊆ unionTiles A) (v : capped B b d ⊆ unionTiles B)
    (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d) (ad : a ≠ d) :
    Disjoint (capped A a c) (capped B b d) := by
  apply Set.disjoint_left.mpr
  intro z h k
  obtain ⟨x,hx,hit⟩ := mem_union.mp (u h)
  obtain ⟨y,hy,endHit⟩ := mem_union.mp (v k)
  rcases h with inside|h
  · exact tile_outside (show y ∉ A from Set.disjoint_left.mp off.symm hy) endHit inside
  rcases k with inside|k
  · exact tile_outside (show x ∉ B from Set.disjoint_left.mp off hx) hit inside
  simp only [mem_insert_iff,mem_singleton_iff] at h k
  grind

structure Contact {R : ℕ} (D : Pointed (boxAround 0 R)) where
  x : Site
  rim : latticeDist 0 x = R
  angle : ℝ
  turn : angle ∈ Ioc 0 (2*π)
  hit : D.edge angle ∈ tile x

namespace Contact
variable {R : ℕ} {D : Pointed (boxAround 0 R)}
def key (a : Contact D) := rimKey R a.x

theorem distinct {a b : Contact D} (ne : a.angle ≠ b.angle) : D.edge a.angle ≠ D.edge b.angle := by
  intro eq
  apply ne
  rw [← D.offset_edge a.turn,← D.offset_edge b.turn,eq]

theorem crossings (rp : 2 ≤ R) {a b c d : Contact D}
    (ab : a.angle < b.angle) (bc : b.angle < c.angle) (cd : c.angle < d.angle)
    (p : a.key ≠ b.key) (q : a.key ≠ d.key) (u : c.key ≠ b.key) (v : c.key ≠ d.key) :
    interlace a.key b.key c.key d.key := by
  by_contra miss
  obtain ⟨A,B,sa,sb,off,ac,bd⟩ := split_if_not_interlace rp a.rim c.rim b.rim d.rim p q u v miss
  obtain ⟨w,sw⟩ := end_cap ac a.hit c.hit
  obtain ⟨k,sk⟩ := end_cap bd b.hit d.hit
  have dis := caps_apart off sw sk (distinct ab.ne) (distinct bc.ne) (distinct cd.ne)
    (distinct ((ab.trans bc).trans cd).ne)
  have extA := sw.trans (show unionTiles A ⊆ closure (tileRegion (boxAround 0 R)) by
    rw [← closure_tiles];exact closure_mono (tileRegion_mono sa))
  have extB := sk.trans (show unionTiles B ⊆ closure (tileRegion (boxAround 0 R)) by
    rw [← closure_tiles];exact closure_mono (tileRegion_mono sb))
  have trace := chart_trace D extA extB dis w k
  simp only [D.relative_edge] at trace
  exact opposed_traces ab.le bc.le cd.le (by linarith only [a.turn.1,d.turn.2]) trace

end Contact

#print axioms Contact.crossings
end KiwiLean.R404.Triangular.PivotalAngle
