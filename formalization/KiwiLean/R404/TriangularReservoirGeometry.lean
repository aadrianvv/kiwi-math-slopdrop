import KiwiLean.R404.TriangularPaths

/-! R404: FISHER §4's deterministic path and mass mechanism on the
triangular lattice. A reservoir interior can only be exited through its
given boundary; the latter is connected without using any hidden site.
Neither selecting such boundaries nor estimating their frequency is
assumed to follow from this module. -/

noncomputable section

open Set Relation Function
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

/-- A family of prescribed reservoirs. The key edge condition is a
checkable lattice separation property, not an assumption that the
percolation reachability or volume conclusion already holds. -/
structure ReservoirGeometry (ι : Type*) where
  interior : ι → Set Site
  boundary : ι → Set Site
  disjoint : Pairwise (Disjoint on interior)
  boundary_visible : ∀ i j, Disjoint (boundary i) (interior j)
  separates : ∀ i ⦃x y⦄, x ∈ interior i → adjacent x y → y ∉ interior i →
    y ∈ boundary i
  connected : ∀ i ⦃x y⦄, x ∈ boundary i → y ∈ boundary i → Walk (boundary i) x y
  origin_visible : ∀ i, (0 : Site) ∉ interior i

namespace ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

def exterior : Set Site := {x | ∀ i, x ∉ G.interior i}

theorem mem_exterior_iff (x : Site) : x ∈ G.exterior ↔ ∀ i, x ∉ G.interior i := Iff.rfl

theorem boundary_subset_exterior (i : ι) : G.boundary i ⊆ G.exterior :=
  fun _ hx j hj => Set.disjoint_left.mp (G.boundary_visible i j) hx hj

/-- The record requires each given boundary to be open. It does not
require that any prescribed exterior site is attached to it. -/
def BoundariesOpen (ω : Config) : Prop :=
  ∀ i, G.boundary i ⊆ openSites ω

def exteriorSites (ω : Config) : Set Site := openSites ω ∩ G.exterior

def exteriorCluster (ω : Config) : Set Site := {x | Walk (G.exteriorSites ω) 0 x}

def Attached (ω : Config) (i : ι) : Prop :=
  ∃ x ∈ G.boundary i, x ∈ G.exteriorCluster ω

/-- A local copy of the reservoir with its boundary wired open. This
definition reads only the supplied bits of that one strict interior. -/
def wiredSites (i : ι) (bits : G.interior i → Bool) : Set Site :=
  G.boundary i ∪ {x | ∃ hx : x ∈ G.interior i, bits ⟨x,hx⟩ = true}

def wiredCluster (i : ι) (bits : G.interior i → Bool) : Set Site :=
  {x | x ∈ G.interior i ∧ ∃ c ∈ G.boundary i, Walk (G.wiredSites i bits) c x}

def restrictBits (ω : Config) (i : ι) : G.interior i → Bool := fun x => ω x.val

theorem boundary_walk_exterior {ω : Config} (hopen : G.BoundariesOpen ω)
    {i : ι} {x y : Site} (hx : x ∈ G.boundary i) (hy : y ∈ G.boundary i) :
    Walk (G.exteriorSites ω) x y :=
  (G.connected i hx hy).mono (show G.boundary i ⊆ G.exteriorSites ω by
    intro z hz
    exact ⟨hopen i hz,G.boundary_subset_exterior i hz⟩)

theorem wiredSites_subset_open {ω : Config} (hopen : G.BoundariesOpen ω) (i : ι) :
    G.wiredSites i (G.restrictBits ω i) ⊆ openSites ω := by
  intro x hx
  rcases hx with hx | ⟨_,hx⟩
  · exact hopen i hx
  · exact hx

/-- Induction along an actual triangular lattice path. At a visible
vertex we can already reroute the entire prefix through visible sites.
At a hidden vertex we keep the last attached boundary entry as an
anchor and keep the remaining walk inside its local wired component. -/
theorem classify_walk {ω : Config} (hopen : G.BoundariesOpen ω)
    {x : Site} (h : Walk (openSites ω) 0 x) :
    (x ∈ G.exterior → x ∈ G.exteriorCluster ω) ∧
    ∀ i, x ∈ G.interior i →
      ∃ c ∈ G.boundary i, c ∈ G.exteriorCluster ω ∧
        Walk (G.wiredSites i (G.restrictBits ω i)) c x := by
  obtain ⟨hstart,hw⟩ := h
  induction hw with
  | refl =>
    refine ⟨fun h₀ => Walk.refl ⟨hstart,h₀⟩,fun i hi => ?_⟩
    exact (G.origin_visible i hi).elim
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

theorem mem_originCluster_iff_exterior {ω : Config} (hopen : G.BoundariesOpen ω)
    {x : Site} (hx : x ∈ G.exterior) :
    x ∈ originCluster ω ↔ x ∈ G.exteriorCluster ω := by
  constructor
  · intro h
    exact (G.classify_walk hopen (mem_originCluster_iff_walk.mp h)).1 hx
  · intro h
    exact mem_originCluster_iff_walk.mpr (h.mono inter_subset_left)

/-- On a hidden site, attachment of the wired boundary is both necessary
and sufficient for the hidden connected mass to enter the full cluster. -/
theorem mem_originCluster_iff_hidden {ω : Config} (hopen : G.BoundariesOpen ω)
    {i : ι} {x : Site} (hx : x ∈ G.interior i) :
    x ∈ originCluster ω ↔ G.Attached ω i ∧ x ∈ G.wiredCluster i (G.restrictBits ω i) := by
  constructor
  · intro h
    obtain ⟨c,hc,hreach,hw⟩ := (G.classify_walk hopen (mem_originCluster_iff_walk.mp h)).2 i hx
    exact ⟨⟨c,hc,hreach⟩,hx,c,hc,hw⟩
  · rintro ⟨⟨a,ha,hreach⟩,_,c,hc,hw⟩
    have hab := G.boundary_walk_exterior hopen ha hc
    exact mem_originCluster_iff_walk.mpr
      (((hreach.trans hab).mono inter_subset_left).trans
        (hw.mono (G.wiredSites_subset_open hopen i)))

theorem originCluster_eq_glued {ω : Config} (hopen : G.BoundariesOpen ω) :
    originCluster ω = G.exteriorCluster ω ∪
      ⋃ i, if G.Attached ω i then G.wiredCluster i (G.restrictBits ω i) else ∅ := by
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ G.exterior
    · exact Or.inl ((G.mem_originCluster_iff_exterior hopen h).mp hx)
    · have h' : ∃ i, x ∈ G.interior i := by
        simpa only [mem_exterior_iff, not_forall, not_not] using h
      obtain ⟨i,hi⟩ := h'
      obtain ⟨ha,hw⟩ := (G.mem_originCluster_iff_hidden hopen hi).mp hx
      exact Or.inr (mem_iUnion.mpr ⟨i,by simpa only [ha, ite_true] using hw⟩)
  · rintro (he | h)
    · exact mem_originCluster_iff_walk.mpr (he.mono inter_subset_left)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      split_ifs at hi with ha
      · exact (G.mem_originCluster_iff_hidden hopen hi.1).mpr ⟨ha,hi⟩
      · exact (Set.notMem_empty _ hi).elim

/-- Reaching a visible integer layer is already decided by the exterior
bits in that layer's finite box, even when the full cluster is infinite. -/
theorem le_clusterRadius_iff_exterior_layer {ω : Config} (hopen : G.BoundariesOpen ω)
    {r : ℕ} (hr : 0 < r)
    (hvisible : ∀ x, siteRadius x = r → x ∈ G.exterior) :
    (r : ℝ≥0∞) ≤ clusterRadius ω ↔ HitsLayer (G.exteriorSites ω) r := by
  constructor
  · intro hr'
    obtain ⟨x,hx,hw⟩ := (le_clusterRadius_iff_hitsLayer hr).mp hr'
    have hreach := mem_originCluster_iff_walk.mpr (hw.mono inter_subset_left)
    have hwe := (G.mem_originCluster_iff_exterior hopen (hvisible x hx)).mp hreach
    rcases (show Walk (G.exteriorSites ω) 0 x from hwe).prefix_layer hr with ⟨hlt,_⟩ | he
    · rw [hx] at hlt
      exact (lt_irrefl _ hlt).elim
    · exact he
  · rintro ⟨x,hx,hw⟩
    rw [← hx]
    exact siteRadius_le_clusterRadius
      (mem_originCluster_iff_walk.mpr ((hw.mono inter_subset_left).mono
        (show G.exteriorSites ω ⊆ openSites ω from inter_subset_left)))

#print axioms classify_walk
#print axioms originCluster_eq_glued
#print axioms le_clusterRadius_iff_exterior_layer

end ReservoirGeometry
end KiwiLean.R404.Triangular
