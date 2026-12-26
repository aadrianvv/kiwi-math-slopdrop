import KiwiLean.R404.QuadArcRange

/-! Exterior labels on the triangular lattice. At the
midpoint of a boundary edge, only its own exterior site can
contribute to the label. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Arc
variable {V A : Set Site} {x y : Site} {D : Pointed V}

def joins (V A : Set Site) := frontier (tileRegion V) ∩
  (unionTiles A ∩ unionTiles (Vᶜ \ A))

structure Wall (V A : Set Site) : Prop where
  out : A ⊆ Vᶜ
  live : ∃ x y, Exposed V x y ∧ y ∈ A
  few : ∀ a ∈ joins V A, ∀ b ∈ joins V A, a ≠ b → ∀ c ∈ joins V A, c = a ∨ c = b

theorem midpoint (out : A ⊆ Vᶜ) (e : Exposed V x y) :
    middle x y ∈ unionTiles A ↔ y ∈ A := by
  constructor
  · intro h
    obtain ⟨u,mem,hit⟩ := mem_union.mp h
    rcases middle_only e.adj hit with rfl|rfl
    · exact (out mem e.inside).elim
    exact mem
  intro m
  exact mem_union.mpr ⟨y,m,by rw [middle_swap];exact middle_tile (adjacent_symm e.adj)⟩

theorem Wall.labels (w : Wall V A) : Labels V (unionTiles A) (unionTiles (Vᶜ \ A)) := by
  refine ⟨closed_all _,closed_all _,?_,?_,w.few⟩
  · intro z hz
    rw [frontier_tiles] at hz
    obtain ⟨s,m,k⟩ := mem_union.mp hz.2
    by_cases h : s ∈ A
    · exact Or.inl (mem_union.mpr ⟨s,h,k⟩)
    exact Or.inr (mem_union.mpr ⟨s,⟨m,h⟩,k⟩)
  obtain ⟨x,y,e,h⟩ := w.live
  exact ⟨_,e.mem,(midpoint w.out e).mpr h,fun no =>
    ((midpoint (A:=Vᶜ \ A) sdiff_subset e).mp no).2 h⟩

theorem Wall.read (w : Wall V A) {a b : ℝ}
    (ends : Ends D (unionTiles A) (unionTiles (Vᶜ \ A)) a b) (e : Exposed V x y) :
    y ∈ A ↔ D.offset (middle x y) ∈ Ioo a b := by
  rw [← midpoint w.out e]
  exact ends.read e.mem fun h =>
    ((midpoint (A:=Vᶜ \ A) sdiff_subset e).mp h.2).2 ((midpoint w.out e).mp h.1)

#print axioms Wall.read
end Arc

end
end KiwiLean.R404.Triangular.QuadLimit
