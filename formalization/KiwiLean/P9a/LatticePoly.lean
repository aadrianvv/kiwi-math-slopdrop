import KiwiLean.P9a.SliceChart

/-! A lattice polytope recorded by its entire lattice trace, including
lower-dimensional polytopes. -/
namespace KiwiLean.P9a
open Set Wave2_6
open scoped Classical
noncomputable section

variable {d : ℕ}

structure Poly (d : ℕ) where
  pts : Finset (ZVec d)
  sat : ∀ z, standardLattice z ∈ convexHull ℝ (standardLattice '' (pts : Set _)) → z ∈ pts

namespace Poly

def hull (P : Poly d) : Set (RVec d) :=
  convexHull ℝ (standardLattice '' (P.pts : Set _))

def vertices (P : Poly d) : Finset (ZVec d) :=
  P.pts.filter fun z ↦ standardLattice z ∈ P.hull.extremePoints ℝ

def extra (P : Poly d) := P.pts.card - P.vertices.card

variable (P : Poly d)

theorem mem_hull (z : ZVec d) : standardLattice z ∈ P.hull ↔ z ∈ P.pts :=
  ⟨P.sat z, fun h ↦ subset_convexHull ℝ _ ⟨z, h, rfl⟩⟩

theorem mem_vertices (z : ZVec d) :
    z ∈ P.vertices ↔ standardLattice z ∈ P.hull.extremePoints ℝ :=
  ⟨fun h ↦ (Finset.mem_filter.mp h).2,
    fun h ↦ Finset.mem_filter.mpr ⟨P.sat z (extremePoints_subset h), h⟩⟩

theorem vertices_sub : P.vertices ⊆ P.pts := Finset.filter_subset _ _

theorem count : P.vertices.card + P.extra = P.pts.card :=
  Nat.add_sub_of_le (Finset.card_le_card P.vertices_sub)

theorem extreme_eq : P.hull.extremePoints ℝ = standardLattice '' (P.vertices : Set _) := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, _, rfl⟩ := extremePoints_convexHull_subset hx
    exact ⟨z, (P.mem_vertices z).mpr hx, rfl⟩
  rintro ⟨z, hz, rfl⟩
  exact (P.mem_vertices z).mp hz

theorem extra_eq :
    (range (@standardLattice d) ∩ P.hull) \ P.hull.extremePoints ℝ =
      standardLattice '' ((P.pts \ P.vertices : Finset _) : Set _) := by
  ext x
  constructor
  · rintro ⟨⟨⟨z, rfl⟩, hz⟩, h⟩
    exact ⟨z, Finset.mem_sdiff.mpr ⟨(P.mem_hull z).mp hz, mt (P.mem_vertices z).mp h⟩, rfl⟩
  rintro ⟨z, hz, rfl⟩
  obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hz
  exact ⟨⟨mem_range_self z, (P.mem_hull z).mpr h⟩, mt (P.mem_vertices z).mpr hn⟩

theorem compact : IsCompact P.hull :=
  ((Finset.finite_toSet P.pts).image _).isCompact_convexHull ℝ

theorem convex : Convex ℝ P.hull := convex_convexHull ℝ _

theorem generated : convexHull ℝ (standardLattice '' (P.vertices : Set _)) = P.hull := by
  have he := closure_convexHull_extremePoints P.compact P.convex
  rw [P.extreme_eq,
    (((Finset.finite_toSet P.vertices).image _).isCompact_convexHull ℝ).isClosed.closure_eq] at he
  exact he

theorem of_hull {U : Set (RVec d)} (hu : U.Finite) (hs : U ⊆ range (@standardLattice d)) :
    ∃ Q : Poly d, Q.hull = convexHull ℝ U := by
  have hf := (finite_lattice_inter _ (hu.isCompact_convexHull ℝ)).preimage
    standardLattice_injective.injOn
  let s := hf.toFinset
  have hm (z) : z ∈ s ↔ standardLattice z ∈ convexHull ℝ U := by
    rw [show s = hf.toFinset from rfl, Set.Finite.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_range_self z, h⟩⟩
  have he : convexHull ℝ (standardLattice '' (s : Set _)) = convexHull ℝ U := by
    refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono ?_)
    · rintro _ ⟨z, hz, rfl⟩
      exact (hm z).mp hz
    intro x hx
    obtain ⟨z, rfl⟩ := hs hx
    exact ⟨z, (hm z).mpr (subset_convexHull ℝ _ hx), rfl⟩
  exact ⟨⟨s, fun z h ↦ (hm z).mpr (he ▸ h)⟩, he⟩

end Poly

/-- Finite-trace version of the Helly reduction, with no affine-span restriction. -/
theorem helly_of_poly {k t : ℕ} (h : ∀ P : Poly d, P.extra ≤ k → P.vertices.card ≤ t) :
    IsHellyBound (@standardLattice d) k t := by
  apply helly_of_vertex_bound
  intro U hu hs hc
  obtain ⟨P, he⟩ := Poly.of_hull hu hs
  rw [← he, P.extra_eq, standardLattice_injective.encard_image, encard_coe_eq_coe_finsetCard,
    Finset.card_sdiff_of_subset P.vertices_sub] at hc
  rw [← he, P.extreme_eq, standardLattice_injective.encard_image, encard_coe_eq_coe_finsetCard]
  exact_mod_cast h P (by exact_mod_cast hc)

#print axioms helly_of_poly
end
end KiwiLean.P9a
