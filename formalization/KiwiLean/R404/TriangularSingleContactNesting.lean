import KiwiLean.R404.TriangularSingleEdgeContact
import KiwiLean.R404.TriangularCycleAvoidVertex
import Mathlib.Topology.Subpath

/-! R404: enclosing triangular cycles with one shared site still have
comparable insides. Their traces intersect only at that site; deleting
the site leaves each boundary connected. A horizontal escape ray
avoiding the site rules out mutually trapping the exclusive arcs. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular

theorem sitePoint_mem_edgeImage_iff {a b x : Site} (h : adjacent a b) :
    sitePoint x ∈ edgeImage a b ↔ x ∈ ({a,b} : Set Site) := by
  constructor
  · intro hx
    obtain ⟨c,d,hc,he⟩ := adjacent_unit_image h
    rw [he] at hx
    obtain ⟨t,ht,htx⟩ := hx
    rw [edgePoint_unit] at htx
    have hh := congrArg (parallelCoord d) htx.symm
    rw [parallelCoord_unitPoint,parallelCoord_sitePoint] at hh
    obtain ⟨z,hz,hz'⟩ := unitPoint_endpoints c d (unit_parameter_of_integer ht hh)
    have hzx : z = x := sitePoint_injective (hz'.symm.trans htx.symm)
    rwa [hc,← hzx]
  · intro hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨0,by norm_num,(edgePoint_zero _ _).symm⟩
    · exact ⟨1,by norm_num,(edgePoint_one _ _).symm⟩

namespace LatticeCycle

/-- Connect any noncontact point of a trace to an incident noncontact
vertex in the complement of the other trace. -/
theorem exists_vertex_inside_of_trace_point_off_contact {C D : LatticeCycle}
    {q center : Site} (h : C.vertices ∩ D.vertices ⊆ {q}) (hqD : q ∈ D.vertices) {z : Plane}
    (hz : z ∈ C.trace) (hcomp : JoinedIn D.traceᶜ (sitePoint center) z) :
    ∃ x ∈ C.vertices \ ({q} : Set Site), x ∈ D.inside center := by
  have hTrace := trace_inter_subset_singleton q h
  have hzNo : z ≠ sitePoint q :=
    fun he => hcomp.target_mem (he.symm ▸ D.sitePoint_mem_trace hqD)
  obtain ⟨e,he⟩ := mem_iUnion.mp hz
  have heAdj := C.adjacent_of_mem_edges e.property
  have heMem := C.edge_endpoints_mem_vertices e.property
  have hEdge : edgeImage e.val.1 e.val.2 ⊆ C.trace := fun w hw => mem_iUnion.mpr ⟨e,hw⟩
  have haux {a b : Site} (ha : a ∈ C.vertices) (hn : a ≠ q) (hb : adjacent a b)
      (hEs : edgeImage a b ⊆ C.trace) (hZ : z ∈ edgeImage a b) :
      ∃ x ∈ C.vertices \ ({q} : Set Site), x ∈ D.inside center := by
    obtain ⟨t,ht,hr⟩ := hZ
    let f (s : ℝ) := edgePoint a b (s*t)
    have hc : Continuous f := by unfold f edgePoint; fun_prop
    have hj : JoinedIn D.traceᶜ (sitePoint a) z := by
      refine JoinedIn.ofLine hc.continuousOn ?_ ?_ ?_
      · simp [f,edgePoint_zero]
      · simpa [f] using hr.symm
      · rintro w ⟨s,hs,rfl⟩
        have hst : s*t ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hs.1 ht.1,(mul_le_mul_of_nonneg_right hs.2 ht.1).trans (by simpa using ht.2)⟩
        have hf : f s ∈ edgeImage a b := ⟨s*t,hst,rfl⟩
        intro hd
        have hh : f s = sitePoint q := hTrace ⟨hEs hf,hd⟩
        have hqEdge : sitePoint q ∈ edgeImage a b := hh ▸ hf
        have hqb := (sitePoint_mem_edgeImage_iff hb).mp hqEdge
        simp only [mem_insert_iff,mem_singleton_iff] at hqb
        rcases hqb with hqA | hqB
        · exact hn hqA.symm
        · have hs1 : s*t = 1 := edgePoint_injective (adjacent_ne hb) (hh.trans
            (by rw [hqB,edgePoint_one]))
          have hst' : s*t ≤ t := by simpa using (mul_le_mul_of_nonneg_right hs.2 ht.1)
          rw [hs1] at hst'
          have ht1 : t = 1 := le_antisymm ht.2 hst'
          exact hzNo (by rw [hr,ht1,edgePoint_one,hqB])
    exact ⟨a,⟨ha,hn⟩,hcomp.trans hj.symm⟩
  by_cases hq : e.val.1 = q
  · rw [edgeImage_symm] at he hEdge
    exact haux heMem.2 (fun hn => adjacent_ne heAdj (hq.trans hn.symm)) (adjacent_symm heAdj) hEdge he
  · exact haux heMem.1 hq heAdj hEdge he


theorem vertices_except_contact_inside_of_not_subset {C D : LatticeCycle} {q center : Site}
    (h : C.vertices ∩ D.vertices ⊆ {q}) (hqC : q ∈ C.vertices) (hqD : q ∈ D.vertices)
    (hnot : ¬ C.inside center ⊆ D.inside center) :
    D.vertices \ {q} ⊆ C.inside center := by
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hnot
  change JoinedIn C.traceᶜ (sitePoint center) (sitePoint x) at hx
  have hp : ∃ w, hx.somePath w ∈ D.trace := by
    by_contra! hn
    exact hx' ⟨hx.somePath,hn⟩
  obtain ⟨w,hw⟩ := hp
  have hcomp : JoinedIn C.traceᶜ (sitePoint center) (hx.somePath w) := by
    have hh : JoinedIn C.traceᶜ (hx.somePath 0) (hx.somePath w) :=
      ⟨hx.somePath.subpath 0 w,fun _ => hx.somePath_mem _⟩
    simpa only [Path.source] using hh
  have h' : D.vertices ∩ C.vertices ⊆ {q} := fun a ha => h ⟨ha.2,ha.1⟩
  obtain ⟨a,ha,ha'⟩ := exists_vertex_inside_of_trace_point_off_contact h' hqC hw hcomp
  have hdis : Disjoint (D.vertices \ ({q} : Set Site)) C.vertices :=
    Set.disjoint_left.mpr fun _ hv hv' => hv.2 (h ⟨hv',hv.1⟩)
  intro x hx'
  exact C.inside_of_walk_disjoint_vertices ha' (D.walk_delete_vertex hqD ha hx') hdis

end LatticeCycle

namespace AnnularCandidate

variable {center : Site} {t : ℕ}

theorem inside_comparable_of_one_contact (C D : AnnularCandidate center t) (q : Site)
    (h : C.boundary ∩ D.boundary ⊆ {q}) (hqC : q ∈ C.boundary) (hqD : q ∈ D.boundary) :
    C.inside ⊆ D.inside ∨ D.inside ⊆ C.inside := by
  by_contra! hn
  have hd := LatticeCycle.vertices_except_contact_inside_of_not_subset h hqC hqD hn.1
  have h' : D.boundary ∩ C.boundary ⊆ {q} := fun _ hb => h ⟨hb.2,hb.1⟩
  have hc := LatticeCycle.vertices_except_contact_inside_of_not_subset h' hqD hqC hn.2
  let U := C.inside ∪ D.inside
  have hUfin : U.Finite := C.finite_inside.union D.finite_inside
  have hcenter : center ≠ q := by
    intro he
    exact C.property.1.1 (he.symm ▸ hqC)
  obtain ⟨d,hdir,havoid⟩ := exists_horizontalRay_avoiding hcenter
  have hstay (n : ℕ) : horizontalRay center d n ∈ U := by
    induction n with
    | zero =>
      rw [horizontalRay_zero]
      exact Or.inl (C.val.center_mem_inside C.property.1.1)
    | succ n ih =>
      by_contra hout
      have hnoC : horizontalRay center d (n+1) ∉ C.inside := fun hh => hout (Or.inl hh)
      have hnoD : horizontalRay center d (n+1) ∉ D.inside := fun hh => hout (Or.inr hh)
      have he := adjacent_horizontalRay center hdir n
      rcases (show horizontalRay center d n ∈ C.inside ∪ D.inside from ih) with hI | hI
      · exact hnoD (hc ⟨C.val.adjacent_leave_inside hI he hnoC,havoid (n+1)⟩)
      · exact hnoC (hd ⟨D.val.adjacent_leave_inside hI he hnoD,havoid (n+1)⟩)
  let _ : Finite U := hUfin.to_subtype
  let _ : Finite ℕ := Finite.of_injective (fun n => (⟨horizontalRay center d n,hstay n⟩ : U))
      (fun a b h' => horizontalRay_injective center hdir (congrArg Subtype.val h'))
  exact _root_.not_finite ℕ

theorem exteriorEnvelope_of_one_contact (C D : AnnularCandidate center t) (q : Site)
    (h : C.boundary ∩ D.boundary ⊆ {q}) (hqC : q ∈ C.boundary) (hqD : q ∈ D.boundary) :
    ∃ E : AnnularCandidate center t,
      C.inside ∪ D.inside ⊆ E.inside ∧ E.boundary ⊆ C.boundary ∪ (D.boundary \ C.inside) :=
  exteriorEnvelope_of_comparable C D (inside_comparable_of_one_contact C D q h hqC hqD)

end AnnularCandidate

#print axioms AnnularCandidate.inside_comparable_of_one_contact

end KiwiLean.R404.Triangular
