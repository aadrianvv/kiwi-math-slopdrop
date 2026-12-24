import KiwiLean.R404.TriangularContourGeometry
import KiwiLean.R404.TriangularReservoirScale

/-! R404: genuine planar cycle geometry in integer boxes. A box whose
sites miss the contour is filled on the center side. Conversely a
cycle's bounded inside cannot extend beyond a box containing its
vertices, because a lattice path can escape arbitrarily far without
leaving the exterior of that box. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular

theorem walk_integer_row {l u b a c : ℤ} {T : Set ℤ}
    (hb : b ∈ T) (ha : a ∈ Icc l u) (hc : c ∈ Icc l u) :
    Walk (Icc l u ×ˢ T : Set Site) (a,b) (c,b) := by
  revert hc
  refine Int.inductionOn' c a (fun _ => Walk.refl ⟨ha,hb⟩) ?_ ?_
  · intro j hja ih hj
    have hj' : j ∈ Icc l u := ⟨ha.1.trans hja, (show j ≤ j+1 by omega).trans hj.2⟩
    exact (ih hj').tail (Or.inl ⟨by norm_num,rfl⟩) ⟨hj,hb⟩
  · intro j hja ih hj
    have hj' : j ∈ Icc l u := ⟨hj.1.trans (show j-1 ≤ j by omega),hja.trans ha.2⟩
    exact (ih hj').tail (Or.inl ⟨by norm_num,rfl⟩) ⟨hj,hb⟩

theorem walk_integer_column {l u a b d : ℤ} {T : Set ℤ}
    (ha : a ∈ T) (hb : b ∈ Icc l u) (hd : d ∈ Icc l u) :
    Walk (T ×ˢ Icc l u : Set Site) (a,b) (a,d) := by
  revert hd
  refine Int.inductionOn' d b (fun _ => Walk.refl ⟨ha,hb⟩) ?_ ?_
  · intro j hjb ih hj
    have hj' : j ∈ Icc l u := ⟨hb.1.trans hjb, (show j ≤ j+1 by omega).trans hj.2⟩
    exact (ih hj').tail (Or.inr (Or.inl ⟨rfl,by norm_num⟩)) ⟨ha,hj⟩
  · intro j hjb ih hj
    have hj' : j ∈ Icc l u := ⟨hj.1.trans (show j-1 ≤ j by omega),hjb.trans hb.2⟩
    exact (ih hj').tail (Or.inr (Or.inl ⟨rfl,by norm_num⟩)) ⟨ha,hj⟩

theorem walk_boxAround {center x y : Site} {r : ℕ}
    (hx : x ∈ boxAround center r) (hy : y ∈ boxAround center r) :
    Walk (boxAround center r) x y := by
  rw [boxAround_eq_prod] at hx hy ⊢
  exact (walk_integer_row hx.2 hx.1 hy.1).trans (walk_integer_column hy.1 hx.2 hy.2)

theorem sitePoint_mem_trace_iff_vertices (C : LatticeCycle) (x : Site) :
    sitePoint x ∈ C.trace ↔ x ∈ C.vertices := by
  constructor
  · intro hx
    obtain ⟨e,he⟩ := mem_iUnion.mp hx
    obtain ⟨a,d,ha,hae⟩ := adjacent_unit_image (C.adjacent_of_mem_edges e.property)
    rw [hae] at he
    obtain ⟨t,ht,h⟩ := he
    rw [edgePoint_unit] at h
    have hp := congrArg (parallelCoord d) h.symm
    rw [parallelCoord_unitPoint,parallelCoord_sitePoint] at hp
    obtain ⟨z,hz,hz'⟩ := unitPoint_endpoints a d (unit_parameter_of_integer ht hp)
    have hzx : z = x := sitePoint_injective (hz'.symm.trans h.symm)
    rw [hzx,← ha] at hz
    obtain ⟨h₁,h₂⟩ := C.edge_endpoints_mem_vertices e.property
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with hz | hz
    · exact hz.symm ▸ h₁
    · exact hz.symm ▸ h₂
  · exact C.sitePoint_mem_trace

namespace LatticeCycle

variable (C : LatticeCycle)

/-- The center lies off the trace and has a bounded lattice inside.
This is the enclosing condition, as opposed to a particular label
on a chosen Jordan component. -/
def Surrounds (center : Site) : Prop :=
  center ∉ C.vertices ∧ ∃ R : ℕ, C.inside center ⊆ boxAround center R

theorem center_mem_inside {center : Site} (h : center ∉ C.vertices) :
    center ∈ C.inside center :=
  JoinedIn.refl (fun ht => h ((sitePoint_mem_trace_iff_vertices C center).mp ht))

theorem inside_of_walk_disjoint_vertices {center x y : Site} {U : Set Site}
    (hx : x ∈ C.inside center) (hw : Walk U x y) (hd : Disjoint U C.vertices) :
    y ∈ C.inside center := by
  obtain ⟨_,hwalk⟩ := hw
  induction hwalk with
  | refl => exact hx
  | tail _ he ih =>
    by_contra hn
    exact Set.disjoint_left.mp hd he.2 (C.adjacent_leave_inside ih he.1 hn)

theorem box_subset_inside_of_vertices_outside {center : Site} {r : ℕ}
    (h : Disjoint (boxAround center r) C.vertices) :
    boxAround center r ⊆ C.inside center := by
  have hc : center ∈ boxAround center r := by change latticeDist center center ≤ r; simp [latticeDist,siteRadius_zero]
  intro x hx
  exact C.inside_of_walk_disjoint_vertices (C.center_mem_inside (Set.disjoint_left.mp h hc))
    (walk_boxAround hc hx) h

/-- Axis-aligned paths in the exterior of a max-norm integer box reach
arbitrarily far from the center. -/
theorem exists_walk_outside_box {center x : Site} {r : ℕ}
    (hx : x ∉ boxAround center r) (L : ℕ) :
    ∃ y ∉ boxAround center L, Walk (boxAround center r)ᶜ x y := by
  rw [boxAround_eq_prod] at hx
  change ¬ ((center.1-(r : ℤ) ≤ x.1 ∧ x.1 ≤ center.1+r) ∧
    (center.2-(r : ℤ) ≤ x.2 ∧ x.2 ≤ center.2+r)) at hx
  have he : x.1 < center.1-(r : ℤ) ∨ center.1+r < x.1 ∨
      x.2 < center.2-r ∨ center.2+r < x.2 := by omega
  rcases he with h | h | h | h
  · let d := min x.1 (center.1-(L : ℤ)-1)
    have hd : d ≤ x.1 := min_le_left _ _
    have hd' : d ≤ center.1-(L : ℤ)-1 := min_le_right _ _
    refine ⟨(d,x.2),?_,?_⟩
    · rw [boxAround_eq_prod]
      exact fun q => (not_le_of_gt (show d < center.1-(L : ℤ) by omega)) q.1.1
    · refine (walk_integer_row (T := {x.2}) (l := d) (u := x.1)
        (Set.mem_singleton _) ⟨hd,le_rfl⟩ ⟨le_rfl,hd⟩).mono ?_
      intro y hy hb
      rw [boxAround_eq_prod] at hb
      exact (not_le_of_gt (lt_of_le_of_lt hy.1.2 h)) hb.1.1
  · let d := max x.1 (center.1+(L : ℤ)+1)
    have hd : x.1 ≤ d := le_max_left _ _
    have hd' : center.1+(L : ℤ)+1 ≤ d := le_max_right _ _
    refine ⟨(d,x.2),?_,?_⟩
    · rw [boxAround_eq_prod]
      exact fun q => (not_le_of_gt (show center.1+(L : ℤ) < d by omega)) q.1.2
    · refine (walk_integer_row (T := {x.2}) (l := x.1) (u := d)
        (Set.mem_singleton _) ⟨le_rfl,hd⟩ ⟨hd,le_rfl⟩).mono ?_
      intro y hy hb
      rw [boxAround_eq_prod] at hb
      exact (not_le_of_gt (lt_of_lt_of_le h hy.1.1)) hb.1.2
  · let d := min x.2 (center.2-(L : ℤ)-1)
    have hd : d ≤ x.2 := min_le_left _ _
    have hd' : d ≤ center.2-(L : ℤ)-1 := min_le_right _ _
    refine ⟨(x.1,d),?_,?_⟩
    · rw [boxAround_eq_prod]
      exact fun q => (not_le_of_gt (show d < center.2-(L : ℤ) by omega)) q.2.1
    · refine (walk_integer_column (T := {x.1}) (l := d) (u := x.2)
        (Set.mem_singleton _) ⟨hd,le_rfl⟩ ⟨le_rfl,hd⟩).mono ?_
      intro y hy hb
      rw [boxAround_eq_prod] at hb
      exact (not_le_of_gt (lt_of_le_of_lt hy.2.2 h)) hb.2.1
  · let d := max x.2 (center.2+(L : ℤ)+1)
    have hd : x.2 ≤ d := le_max_left _ _
    have hd' : center.2+(L : ℤ)+1 ≤ d := le_max_right _ _
    refine ⟨(x.1,d),?_,?_⟩
    · rw [boxAround_eq_prod]
      exact fun q => (not_le_of_gt (show center.2+(L : ℤ) < d by omega)) q.2.2
    · refine (walk_integer_column (T := {x.1}) (l := x.2) (u := d)
        (Set.mem_singleton _) ⟨le_rfl,hd⟩ ⟨hd,le_rfl⟩).mono ?_
      intro y hy hb
      rw [boxAround_eq_prod] at hb
      exact (not_le_of_gt (lt_of_lt_of_le h hy.2.1)) hb.2.2

theorem inside_subset_box_of_vertices {center : Site} {r : ℕ}
    (hc : C.Surrounds center) (h : C.vertices ⊆ boxAround center r) :
    C.inside center ⊆ boxAround center r := by
  intro x hx
  by_contra hn
  obtain ⟨L,hL⟩ := hc.2
  obtain ⟨y,hy,hw⟩ := exists_walk_outside_box hn L
  have hd : Disjoint (boxAround center r)ᶜ C.vertices :=
    Set.disjoint_left.mpr fun _ hy' hv => hy' (h hv)
  exact hy (hL (C.inside_of_walk_disjoint_vertices hx hw hd))

/-- If all vertices are in an annulus and the cycle surrounds its
center, the whole inner box is inside and the whole inside lies in
the outer box. This is the deterministic box hypothesis in FISHER. -/
theorem annular_inside_sandwich {center : Site} {r R : ℕ} (hC : C.Surrounds center)
    (h₁ : ∀ a ∈ C.vertices, r < latticeDist center a)
    (h₂ : ∀ a ∈ C.vertices, latticeDist center a ≤ R) :
    boxAround center r ⊆ C.inside center ∧ C.inside center ⊆ boxAround center R :=
  ⟨C.box_subset_inside_of_vertices_outside (Set.disjoint_left.mpr
      fun _ h h' => (not_lt_of_ge h) (h₁ _ h')),
    C.inside_subset_box_of_vertices hC h₂⟩

#print axioms sitePoint_mem_trace_iff_vertices
#print axioms annular_inside_sandwich

end LatticeCycle
end KiwiLean.R404.Triangular
