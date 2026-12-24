import KiwiLean.R404.TriangularAttachmentReplacement
import Mathlib.Topology.Subpath

/-! R404: enclosing triangular cycles with disjoint sites are nested.
This discharges the non-touching planar case of the exterior-envelope
lemma. What remains is the genuinely intersecting, incomparable
polygon surgery, not a nesting assumption for disjoint circuits. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular

namespace LatticeCycle

theorem trace_disjoint_of_vertices_disjoint {C D : LatticeCycle}
    (h : Disjoint C.vertices D.vertices) : Disjoint C.trace D.trace := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨a,ha⟩ := mem_iUnion.mp hz
  obtain ⟨b,hb⟩ := mem_iUnion.mp hz'
  obtain ⟨x,hxa,hxb⟩ := adjacent_edge_images_nonempty_implies_common_site
    (C.adjacent_of_mem_edges a.property) (D.adjacent_of_mem_edges b.property) ⟨z,ha,hb⟩
  have hc := C.edge_endpoints_mem_vertices a.property
  have hd := D.edge_endpoints_mem_vertices b.property
  simp only [mem_insert_iff,mem_singleton_iff] at hxa hxb
  have hC : x ∈ C.vertices := hxa.elim (fun h => h.symm ▸ hc.1) (fun h => h.symm ▸ hc.2)
  have hD : x ∈ D.vertices := hxb.elim (fun h => h.symm ▸ hd.1) (fun h => h.symm ▸ hd.2)
  exact Set.disjoint_left.mp h hC hD

/-- If a polygon point is reachable in the complement of the other
trace, an incident edge takes the point to a polygon vertex while
remaining in that same complement component. -/
theorem exists_vertex_inside_of_trace_point {C D : LatticeCycle}
    (h : Disjoint C.vertices D.vertices) {center : Site} {z : Plane}
    (hz : z ∈ C.trace) (hcomp : JoinedIn D.traceᶜ (sitePoint center) z) :
    ∃ x ∈ C.vertices, x ∈ D.inside center := by
  obtain ⟨a,⟨t,ht,hr⟩⟩ := mem_iUnion.mp hz
  let f (s : ℝ) := edgePoint a.val.1 a.val.2 (s*t)
  have hcont : Continuous f := by unfold f edgePoint; fun_prop
  have hj : JoinedIn D.traceᶜ (sitePoint a.val.1) z := by
    refine JoinedIn.ofLine hcont.continuousOn ?_ ?_ ?_
    · simp [f,edgePoint,sitePoint]
    · simpa [f] using hr.symm
    · rintro w ⟨s,hs,rfl⟩
      have hst : s*t ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hs.1 ht.1,(mul_le_mul_of_nonneg_right hs.2 ht.1).trans (by simpa using ht.2)⟩
      have hw : f s ∈ C.trace := mem_iUnion.mpr ⟨a,⟨s*t,hst,rfl⟩⟩
      exact fun hd => Set.disjoint_left.mp (trace_disjoint_of_vertices_disjoint h) hw hd
  exact ⟨a.val.1,(C.edge_endpoints_mem_vertices a.property).1,hcomp.trans hj.symm⟩

/-- Failure of inside inclusion between disjoint contours forces the
other boundary entirely into the first one's inside. -/
theorem vertices_inside_of_not_inside_subset {C D : LatticeCycle}
    (h : Disjoint C.vertices D.vertices) (center : Site)
    (hnot : ¬ C.inside center ⊆ D.inside center) :
    D.vertices ⊆ C.inside center := by
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hnot
  change JoinedIn C.traceᶜ (sitePoint center) (sitePoint x) at hx
  have hp : ∃ q, hx.somePath q ∈ D.trace := by
    by_contra! hn
    exact hx' ⟨hx.somePath,hn⟩
  obtain ⟨q,hq⟩ := hp
  have hcomp : JoinedIn C.traceᶜ (sitePoint center) (hx.somePath q) := by
    have hh : JoinedIn C.traceᶜ (hx.somePath 0) (hx.somePath q) :=
      ⟨hx.somePath.subpath 0 q, fun _ => hx.somePath_mem _⟩
    simpa only [Path.source] using hh
  obtain ⟨a,ha,ha'⟩ := exists_vertex_inside_of_trace_point h.symm hq hcomp
  intro b hb
  exact C.inside_of_walk_disjoint_vertices ha' (D.walk_vertices ha hb) h.symm

end LatticeCycle

namespace AnnularCandidate

variable {center : Site} {t : ℕ}

theorem inside_comparable_of_boundary_disjoint (C D : AnnularCandidate center t)
    (h : Disjoint C.boundary D.boundary) : C.inside ⊆ D.inside ∨ D.inside ⊆ C.inside := by
  by_contra! hn
  have hd := LatticeCycle.vertices_inside_of_not_inside_subset h center hn.1
  have hc := LatticeCycle.vertices_inside_of_not_inside_subset h.symm center hn.2
  let U := C.inside ∪ D.inside
  let y : Site := (center.1+(t : ℤ)+1,center.2)
  have hy : y ∉ boxAround center t := by
    rw [boxAround_eq_prod]
    intro h
    have hh : y.1 ≤ center.1+(t : ℤ) := h.1.2
    unfold y at hh
    omega
  have hyU : y ∉ U := fun h =>
    hy (h.elim (fun h => C.inside_subset_box h) (fun h => D.inside_subset_box h))
  have hjoin : Walk (univ : Set Site) center y := by
    have hh : center.1 ≤ y.1 := by unfold y; omega
    exact (walk_integer_row (l := center.1) (u := y.1) (T := {center.2})
      (Set.mem_singleton _) ⟨le_rfl,hh⟩ ⟨hh,le_rfl⟩).mono (subset_univ _)
  have hz : center ∈ U := Or.inl (C.val.center_mem_inside C.property.1.1)
  rcases hjoin.stay_or_first_exit hz with hstay | ⟨a,b,ha,hab,_,hb⟩
  · exact hyU hstay.target_mem.2
  · have hbnC : b ∉ C.inside := fun h => hb (Or.inl h)
    have hbnD : b ∉ D.inside := fun h => hb (Or.inr h)
    rcases (show a ∈ U from ha.target_mem.2) with ha | ha
    · exact hbnD (hc (C.val.adjacent_leave_inside ha hab hbnC))
    · exact hbnC (hd (D.val.adjacent_leave_inside ha hab hbnD))

theorem exteriorEnvelope_of_boundary_disjoint (C D : AnnularCandidate center t)
    (h : Disjoint C.boundary D.boundary) :
    ∃ E : AnnularCandidate center t,
      C.inside ∪ D.inside ⊆ E.inside ∧ E.boundary ⊆ C.boundary ∪ (D.boundary \ C.inside) :=
  exteriorEnvelope_of_comparable C D (inside_comparable_of_boundary_disjoint C D h)

end AnnularCandidate

#print axioms AnnularCandidate.inside_comparable_of_boundary_disjoint
#print axioms AnnularCandidate.exteriorEnvelope_of_boundary_disjoint

end KiwiLean.R404.Triangular
