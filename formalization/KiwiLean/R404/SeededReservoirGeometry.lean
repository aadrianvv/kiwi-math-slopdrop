import KiwiLean.R404.TriangularReservoirGeometry

/-! Reroute from a visible boundary seed instead of the lattice origin. -/

noncomputable section
open Set
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular.ReservoirGeometry
variable {ι : Type*} (G : ReservoirGeometry ι)

/-- Induction along an actual triangular lattice path. At a visible
vertex we can already reroute the entire prefix through visible sites.
At a hidden vertex we keep the last attached boundary entry as an
anchor and keep the remaining walk inside its local wired component. -/
theorem classify_walk_from {ω : Config} (hopen : G.BoundariesOpen ω) {seed : Site}
    (hseed : seed ∈ G.exterior)
    {x : Site} (h : Walk (openSites ω) seed x) :
    (x ∈ G.exterior → Walk (G.exteriorSites ω) seed x) ∧
    ∀ i, x ∈ G.interior i →
      ∃ c ∈ G.boundary i, Walk (G.exteriorSites ω) seed c ∧
        Walk (G.wiredSites i (G.restrictBits ω i)) c x := by
  obtain ⟨hstart,hw⟩ := h
  induction hw with
  | refl =>
    refine ⟨fun h₀ => Walk.refl ⟨hstart,h₀⟩,fun i hi => ?_⟩
    exact (hseed i hi).elim
  | @tail x y _ he ih =>
    refine ⟨?_,?_⟩
    · intro hy
      by_cases hx : x ∈ G.exterior
      · exact (ih.1 hx).tail he.1 ⟨he.2,hy⟩
      · have : ∃ i, x ∈ G.interior i := by
          simpa only [mem_exterior_iff, not_forall, not_not] using hx
        obtain ⟨i,hxi⟩ := this
        have hyC := G.separates i hxi he.1 (hy i)
        obtain ⟨c,hc,hreach,_⟩ := ih.2 i hxi
        exact hreach.trans (G.boundary_walk_exterior hopen hc hyC)
    · intro i hy
      have hyopen : y ∈ G.wiredSites i (G.restrictBits ω i) :=
        Or.inr ⟨hy,he.2⟩
      by_cases hx : x ∈ G.interior i
      · obtain ⟨c,hc,hreach,hloc⟩ := ih.2 i hx
        exact ⟨c,hc,hreach,hloc.tail he.1 hyopen⟩
      · have hxC := G.separates i hy (adjacent_symm he.1) hx
        have hreach := ih.1 (G.boundary_subset_exterior i hxC)
        exact ⟨x,hxC,hreach,(Walk.refl (Or.inl hxC)).tail he.1 hyopen⟩

/-- The selected wired circuit need not contain the lattice origin. -/
theorem seededCluster_eq_glued {ω : Config} (hopen : G.BoundariesOpen ω)
    {seed : Site} (hseed : seed ∈ G.exterior) :
    {x | Walk (openSites ω) seed x} =
      {x | Walk (G.exteriorSites ω) seed x} ∪
      ⋃ i, if (∃ c ∈ G.boundary i, Walk (G.exteriorSites ω) seed c) then
         G.wiredCluster i (G.restrictBits ω i) else ∅ := by
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ G.exterior
    · exact Or.inl ((G.classify_walk_from hopen hseed hx).1 h)
    · have h' : ∃ i, x ∈ G.interior i := by
        simpa only [mem_exterior_iff, not_forall, not_not] using h
      obtain ⟨i,hi⟩ := h'
      obtain ⟨c,hc,hw,hl⟩ := (G.classify_walk_from hopen hseed hx).2 i hi
      have ha : ∃ u ∈ G.boundary i, Walk (G.exteriorSites ω) seed u := ⟨c,hc,hw⟩
      exact Or.inr (mem_iUnion.mpr ⟨i,by
        rw [ite_eq_left ha]
        exact ⟨hi,c,hc,hl⟩⟩)
  · rintro (he | h)
    · exact he.mono inter_subset_left
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      split_ifs at hi with ha
      · obtain ⟨a,ha,hs⟩ := ha
        obtain ⟨_,c,hc,hw⟩ := hi
        exact (((hs.trans (G.boundary_walk_exterior hopen ha hc)).mono
          inter_subset_left).trans (hw.mono (G.wiredSites_subset_open hopen i)))
      · exact (Set.notMem_empty _ hi).elim

#print axioms seededCluster_eq_glued
end KiwiLean.R404.Triangular.ReservoirGeometry
