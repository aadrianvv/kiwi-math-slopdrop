import KiwiLean.R398.PeelTile

/-!
# Discarding side components does not cost extra chart area

A connected set containing zero and missing the revealed closed tile
stays inside the retained component. No assertion about which discarded
tiles have been read is needed.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Cardy Metric
open scoped Topology
noncomputable section

def unionTiles (V : Set Site) := ⋃ p ∈ V, tile p

theorem mem_union {V : Set Site} {z : ℂ} :
    z ∈ unionTiles V ↔ ∃ p ∈ V, z ∈ tile p := by simp [unionTiles]

theorem closed_union {V : Set Site} (fin : V.Finite) : IsClosed (unionTiles V) :=
  fin.isClosed_biUnion (fun p _ => tile_closed p)

def discard (V : Set Site) (p : Site) := (V \ {p}) \ keep V p

theorem cover_delete {V : Set Site} {p : Site} {z : ℂ} (h : z ∈ tileRegion V)
    (out : z ∉ tile p) : z ∈ unionTiles (keep V p) ∪ unionTiles (discard V p) := by
  obtain ⟨x,hx,t⟩ := mem_union.mp (show z ∈ unionTiles V from interior_subset h)
  by_cases kept : x ∈ keep V p
  · exact Or.inl (mem_union.mpr ⟨x,kept,t⟩)
  · have ne : x ≠ p := fun eq => out (eq ▸ t)
    exact Or.inr (mem_union.mpr ⟨x,⟨⟨hx,ne⟩,kept⟩,t⟩)

theorem disjoint_delete (V : Set Site) (p : Site) :
    Disjoint (unionTiles (keep V p)) (unionTiles (discard V p)) := by
  apply Set.disjoint_left.mpr
  intro z a b
  obtain ⟨x,hx,tx⟩ := mem_union.mp a
  obtain ⟨y,⟨hy,out⟩,ty⟩ := mem_union.mp b
  apply out
  rcases touching tx ty with eq|e
  · exact eq ▸ hx
  · exact keep_adjacent hx e hy.1 hy.2

theorem protected_delete {V : Set Site} (fin : V.Finite) (zero : (0:Site) ∈ V)
    {G : Set ℂ} (connected : IsPreconnected G) (origin : 0 ∈ G) (inside : G ⊆ tileRegion V)
    {p : Site} (avoid : Disjoint G (tile p)) :
    G ⊆ tileRegion (keep V p) := by
  have ne : (0:Site) ≠ p := fun eq => Set.disjoint_left.mp avoid origin (eq ▸ origin_tile)
  have retained : (0:Site) ∈ keep V p := Walk.refl ⟨zero,ne⟩
  have z : (0:ℂ) ∈ unionTiles (keep V p) := mem_union.mpr ⟨0,retained,origin_tile⟩
  have left := closed_union (fin.subset
    (show keep V p ⊆ V from fun _ h => (keep_mem h).1))
  have right := closed_union (fin.subset
    (show discard V p ⊆ V from fun _ h => h.1.1))
  have cover : G ⊆ unionTiles (keep V p) ∪ unionTiles (discard V p) :=
    fun _ h => cover_delete (inside h) (Set.disjoint_left.mp avoid h)
  have away : Disjoint G (unionTiles (discard V p)) := by
    apply Set.disjoint_left.mpr
    intro w hw bad
    obtain ⟨v,_,a,b⟩ := isPreconnected_closed_iff.mp connected _ _ left right
      cover ⟨0,origin,z⟩ ⟨w,hw,bad⟩
    exact Set.disjoint_left.mp (disjoint_delete V p) a b
  let A := tileRegion V \ (tile p ∪ unionTiles (discard V p))
  have op : IsOpen A := isOpen_interior.sdiff ((tile_closed p).union right)
  have sub : A ⊆ unionTiles (keep V p) := fun _ h =>
    (cover_delete h.1 (fun t => h.2 (Or.inl t))).resolve_right (fun k => h.2 (Or.inr k))
  apply Subset.trans _ (interior_maximal sub op)
  intro w hw
  exact ⟨inside hw,fun e => e.elim (Set.disjoint_left.mp avoid hw) (Set.disjoint_left.mp away hw)⟩

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
