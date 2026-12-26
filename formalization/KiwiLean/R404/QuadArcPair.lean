import KiwiLean.R404.QuadTurn

/-! Two spatially separated labels give an actual marked
quadrilateral. All four marks are junctions of the labels. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Arc
variable {V A B : Set Site}

structure Marks (V A B : Set Site) (D : Pointed V) (z : Triple) : Prop where
  start : 0 < z 0
  next : z 0 < z 1
  last : z 1 < z 2
  endpt : z 2 < 2*π
  a : D.edge 0 ∈ joins V A
  b : D.edge (z 0) ∈ joins V A
  c : D.edge (z 1) ∈ joins V B
  d : D.edge (z 2) ∈ joins V B
  first : ∀ {x y}, Exposed V x y → (y ∈ A ↔ D.offset (middle x y) < z 0)
  second : ∀ {x y}, Exposed V x y → (y ∈ B ↔ D.offset (middle x y) ∈ Ioo (z 1) (z 2))

theorem Wall.pair (w : Wall V A) (v : Wall V B)
    (off : Disjoint (unionTiles A) (unionTiles B)) (D : Pointed V) :
    ∃ (E : Pointed V) (z : Triple), E.toDiskMap = D.toDiskMap ∧ Marks V A B E z := by
  obtain ⟨x,y,e,h⟩ := v.live
  let G := D.repoint (D.offset (middle x y))
  have cut : G.edge 0 ∉ unionTiles A := by
    unfold G
    rw [Pointed.repoint_edge,add_zero,D.edge_offset e.mem]
    exact fun m => disjoint_left.mp off m ((midpoint v.out e).mpr h)
  obtain ⟨a,b,ends⟩ := w.labels.interval cut
  let E := G.repoint a
  have ab := ends.order
  have good : E.edge 0 ∉ unionTiles B :=
    disjoint_left.mp off (tip ends _ ⟨le_rfl,sub_nonneg.mpr ab.le⟩)
  obtain ⟨c,d,t⟩ := v.labels.interval good
  have bc : b-a < c := by
    by_contra! h
    exact disjoint_left.mp off (tip ends _ ⟨t.start.le,h⟩) t.first.1
  refine ⟨E,![b-a,c,d],rfl,sub_pos.mpr ab,bc,t.order,t.finish,
    ⟨E.edge_mem _,?_⟩,⟨E.edge_mem _,?_⟩,⟨E.edge_mem _,t.first⟩,⟨E.edge_mem _,t.last⟩,
    fun p => w.shift ends p,fun p => v.read t p⟩
  · change (G.repoint a).edge 0 ∈ _
    rw [Pointed.repoint_edge,add_zero]
    exact ends.first
  change (G.repoint a).edge (b-a) ∈ _
  rw [Pointed.repoint_edge,add_sub_cancel]
  exact ends.last

#print axioms Wall.pair
end Arc

end
end KiwiLean.R404.Triangular.QuadLimit
