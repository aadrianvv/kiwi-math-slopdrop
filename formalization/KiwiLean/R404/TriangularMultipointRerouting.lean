import KiwiLean.R404.TriangularContourGeometry
import KiwiLean.R404.TriangularReservoirArmMoments

/-! R404 PROOF §3: exact multiple-circuit rerouting of actual
nearest-neighbor open walks. This removes arbitrary excursions inside
several disjoint circuit interiors; endpoints hidden inside their target
disks may move to the common circuit. The replacement respects every
other marked disk, including those visited only as intermediate stops. -/

noncomputable section

open Set Relation Function MeasureTheory
open scoped Classical

namespace KiwiLean.R404.Triangular

def OpenBetween (ω : Config) (A B : Set Site) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, Walk (openSites ω) x y

theorem measurableSet_openBetween (A B : Set Site) :
    MeasurableSet {ω | OpenBetween ω A B} := by
  have he : {ω | OpenBetween ω A B} =
      ⋃ a : A, ⋃ b : B, {ω | Walk (openSites ω) a.val b.val} := by
    ext ω
    simp [OpenBetween]
  rw [he]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => measurableSet_walk ?_ _ _
  intro x
  exact (measurableSet_singleton true).preimage (measurable_pi_apply x)

/-- A family of literal contours in pairwise disjoint containing
regions. The center may be the origin, or any of the marked sites. -/
structure MultipointCircuits (ι : Type*) where
  center : ι → Site
  contour : ι → LatticeCycle
  zone : ι → Set Site
  zone_disjoint : Pairwise fun i j => Disjoint (zone i) (zone j)
  inside_subset : ∀ i, (contour i).inside (center i) ⊆ zone i
  rim_subset : ∀ i, (contour i).vertices ⊆ zone i

namespace MultipointCircuits

variable {ι : Type*} (G : MultipointCircuits ι)

abbrev inside (i : ι) : Set Site := (G.contour i).inside (G.center i)
abbrev rim (i : ι) : Set Site := (G.contour i).vertices

def visible : Set Site := {x | ∀ i, x ∉ G.inside i}

def RimsOpen (ω : Config) : Prop := ∀ i, G.rim i ⊆ openSites ω

theorem rim_subset_visible (i : ι) : G.rim i ⊆ G.visible := by
  intro x hx j hj
  by_cases hij : i = j
  · subst j
    exact Set.disjoint_left.mp ((G.contour i).inside_disjoint_vertices (G.center i)) hj hx
  · exact Set.disjoint_left.mp (G.zone_disjoint hij) (G.rim_subset i hx) (G.inside_subset j hj)

private theorem eq_of_mem_inside {x : Site} {i j : ι}
    (hi : x ∈ G.inside i) (hj : x ∈ G.inside j) : i = j := by
  by_contra hn
  exact Set.disjoint_left.mp (G.zone_disjoint hn) (G.inside_subset i hi) (G.inside_subset j hj)

def representative (x : Site) : Site :=
  if h : ∃ i, x ∈ G.inside i then (G.contour (Classical.choose h)).vertex 0 else x

private theorem representative_eq_of_visible {x : Site} (hx : x ∈ G.visible) :
    G.representative x = x :=
  dite_eq_right (fun ⟨i,hi⟩ => hx i hi)

private theorem representative_mem_rim {x : Site} {i : ι} (hx : x ∈ G.inside i) :
    G.representative x ∈ G.rim i := by
  have h : ∃ i, x ∈ G.inside i := ⟨i,hx⟩
  have he := G.eq_of_mem_inside (Classical.choose_spec h) hx
  rw [representative,dite_eq_left h,← he]
  exact ⟨0,rfl⟩

private theorem exists_inside_of_not_visible {x : Site} (hx : x ∉ G.visible) :
    ∃ i, x ∈ G.inside i := by
  by_contra hn
  exact hx fun i hi => hn ⟨i,hi⟩

private theorem representative_mem_visible_open {ω : Config} (h : G.RimsOpen ω)
    {x : Site} (hx : x ∈ openSites ω) :
    G.representative x ∈ openSites ω ∩ G.visible := by
  by_cases hv : x ∈ G.visible
  · rw [G.representative_eq_of_visible hv]
    exact ⟨hx,hv⟩
  · obtain ⟨i,hi⟩ := G.exists_inside_of_not_visible hv
    have hr := G.representative_mem_rim hi
    exact ⟨h i hr,G.rim_subset_visible i hr⟩

private theorem walk_rim_open_visible {ω : Config} (h : G.RimsOpen ω)
    {i : ι} {x y : Site} (hx : x ∈ G.rim i) (hy : y ∈ G.rim i) :
    Walk (openSites ω ∩ G.visible) x y :=
  ((G.contour i).walk_vertices hx hy).mono (show G.rim i ⊆ openSites ω ∩ G.visible from fun _ hz => ⟨h i hz,G.rim_subset_visible i hz⟩)

private theorem walk_representative_of_adjacent {ω : Config} (h : G.RimsOpen ω)
    {x y : Site} (he : adjacent x y) (hx : x ∈ openSites ω) (hy : y ∈ openSites ω) :
    Walk (openSites ω ∩ G.visible) (G.representative x) (G.representative y) := by
  by_cases hv : x ∈ G.visible
  · by_cases hw : y ∈ G.visible
    · rw [G.representative_eq_of_visible hv,G.representative_eq_of_visible hw]
      exact (Walk.refl (show x ∈ openSites ω ∩ G.visible from ⟨hx,hv⟩)).tail he ⟨hy,hw⟩
    · obtain ⟨i,hi⟩ := G.exists_inside_of_not_visible hw
      rw [G.representative_eq_of_visible hv]
      exact G.walk_rim_open_visible h ((G.contour i).adjacent_leave_inside hi (adjacent_symm he) (hv i))
        (G.representative_mem_rim hi)
  · obtain ⟨i,hi⟩ := G.exists_inside_of_not_visible hv
    by_cases hw : y ∈ G.inside i
    · exact G.walk_rim_open_visible h (G.representative_mem_rim hi) (G.representative_mem_rim hw)
    · have hR := (G.contour i).adjacent_leave_inside hi he hw
      rw [G.representative_eq_of_visible (G.rim_subset_visible i hR)]
      exact G.walk_rim_open_visible h (G.representative_mem_rim hi) hR

theorem walk_representative {ω : Config} (h : G.RimsOpen ω) {x y : Site}
    (hw : Walk (openSites ω) x y) :
    Walk (openSites ω ∩ G.visible) (G.representative x) (G.representative y) := by
  obtain ⟨hx,hw⟩ := hw
  induction hw with
  | refl => exact Walk.refl (G.representative_mem_visible_open h hx)
  | @tail a b hp he ih =>
    exact ih.trans (G.walk_representative_of_adjacent h he.1 (Walk.target_mem ⟨hx,hp⟩) he.2)

/-- The target contains each circuit it could touch through a hidden
interior; in particular this holds for a disk containing its own
patch and disjoint from the other patch boxes. -/
def Compatible (A : Set Site) : Prop :=
  ∀ i, (A ∩ G.inside i).Nonempty → G.rim i ⊆ A

theorem compatible_of_disjoint_or_contains_rim {A : Set Site}
    (h : ∀ i, Disjoint A (G.zone i) ∨ G.rim i ⊆ A) : G.Compatible A := by
  intro i hi
  rcases h i with hd | hs
  · obtain ⟨x,hx,hxi⟩ := hi
    exact (Set.disjoint_left.mp hd hx (G.inside_subset i hxi)).elim
  · exact hs

private theorem representative_mem_target {A : Set Site} (h : G.Compatible A)
    {x : Site} (hx : x ∈ A) : G.representative x ∈ A := by
  by_cases hv : x ∈ G.visible
  · rwa [G.representative_eq_of_visible hv]
  · obtain ⟨i,hi⟩ := G.exists_inside_of_not_visible hv
    exact h i ⟨x,hx,hi⟩ (G.representative_mem_rim hi)

theorem openBetween_iff_visible {A B : Set Site} (hA : G.Compatible A) (hB : G.Compatible B)
    {ω : Config} (hω : G.RimsOpen ω) :
    OpenBetween ω A B ↔ ∃ x ∈ A, ∃ y ∈ B, Walk (openSites ω ∩ G.visible) x y := by
  constructor
  · rintro ⟨x,hx,y,hy,hw⟩
    exact ⟨G.representative x,G.representative_mem_target hA hx,G.representative y,
      G.representative_mem_target hB hy,G.walk_representative hω hw⟩
  · rintro ⟨x,hx,y,hy,hw⟩
    exact ⟨x,hx,y,hy,hw.mono Set.inter_subset_left⟩

theorem openBetween_congr_of_agrees_visible {A B : Set Site}
    (hA : G.Compatible A) (hB : G.Compatible B)
    {ω ω' : Config} (hω : G.RimsOpen ω) (hω' : G.RimsOpen ω')
    (he : Set.EqOn ω ω' G.visible) :
    OpenBetween ω A B ↔ OpenBetween ω' A B := by
  have hS : openSites ω ∩ G.visible = openSites ω' ∩ G.visible := by
    ext x
    constructor
    · rintro ⟨hx,hv⟩
      exact ⟨(he hv).symm.trans hx,hv⟩
    · rintro ⟨hx,hv⟩
      exact ⟨(he hv).trans hx,hv⟩
  rw [G.openBetween_iff_visible hA hB hω,G.openBetween_iff_visible hA hB hω',hS]

end MultipointCircuits

#print axioms MultipointCircuits.walk_representative
#print axioms MultipointCircuits.openBetween_congr_of_agrees_visible

end KiwiLean.R404.Triangular
