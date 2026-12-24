import KiwiLean.R404.TriangularBiconnectedContours
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.LocallyPathConnected

/-! R404: exterior-envelope reduction to the standard finite-plane
graph fact that the outer face boundary of a biconnected graph is a
simple cycle. The finite graph, its biconnectivity, the exterior
component, and the conversion from the face boundary to an eligible
larger contour are checked. The graph face theorem is a named input,
not an axiom in this file. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular

def planeBox (z : Site) (r : ℕ) : Set Plane :=
  Icc ((z.1 : ℝ)-r) ((z.1 : ℝ)+r) ×ˢ Icc ((z.2 : ℝ)-r) ((z.2 : ℝ)+r)

theorem sitePoint_mem_planeBox_iff (z x : Site) (r : ℕ) :
    sitePoint x ∈ planeBox z r ↔ x ∈ boxAround z r := by
  rw [boxAround_eq_prod]
  change (((z.1 : ℝ)-r ≤ x.1 ∧ (x.1 : ℝ) ≤ (z.1 : ℝ)+r) ∧
    ((z.2 : ℝ)-r ≤ x.2 ∧ (x.2 : ℝ) ≤ (z.2 : ℝ)+r)) ↔
      ((z.1-(r : ℤ) ≤ x.1 ∧ x.1 ≤ z.1+(r : ℤ)) ∧ (z.2-(r : ℤ) ≤ x.2 ∧ x.2 ≤ z.2+(r : ℤ)))
  exact_mod_cast Iff.rfl

theorem convex_planeBox (z : Site) (r : ℕ) : Convex ℝ (planeBox z r) :=
  (convex_Icc _ _).prod (convex_Icc _ _)

theorem edgeImage_subset_planeBox {z a b : Site} {r : ℕ}
    (ha : a ∈ boxAround z r) (hb : b ∈ boxAround z r) : edgeImage a b ⊆ planeBox z r := by
  rintro p ⟨t,ht,rfl⟩
  have hc := convex_planeBox z r
  have ht₀ : 0 ≤ t := ht.1
  have ht₁ : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hp := hc ((sitePoint_mem_planeBox_iff z a r).mpr ha) ((sitePoint_mem_planeBox_iff z b r).mpr hb)
    ht₁ ht₀ (sub_add_cancel _ _)
  have he : edgePoint a b t = (1-t) • sitePoint a + t • sitePoint b := by
    apply Prod.ext <;> simp only [edgePoint,sitePoint,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  exact he.symm ▸ hp

/-- The exterior of the max-norm plane box is path-connected, being
four convex open half-strips joined around its corners. -/
theorem isPathConnected_planeBox_compl (z : Site) (r : ℕ) :
    IsPathConnected (planeBox z r)ᶜ := by
  let L : Set Plane := Iio ((z.1 : ℝ)-r) ×ˢ univ
  let T : Set Plane := univ ×ˢ Ioi ((z.2 : ℝ)+r)
  let R : Set Plane := Ioi ((z.1 : ℝ)+r) ×ˢ univ
  let B : Set Plane := univ ×ˢ Iio ((z.2 : ℝ)-r)
  have hL : IsPathConnected L := ((convex_Iio _).prod convex_univ).isPathConnected
    ⟨((z.1 : ℝ)-r-1,0),by simp [L]⟩
  have hT : IsPathConnected T := (convex_univ.prod (convex_Ioi _)).isPathConnected
    ⟨(0,(z.2 : ℝ)+r+1),by simp [T]⟩
  have hR : IsPathConnected R := ((convex_Ioi _).prod convex_univ).isPathConnected
    ⟨((z.1 : ℝ)+r+1,0),by simp [R]⟩
  have hB : IsPathConnected B := (convex_univ.prod (convex_Iio _)).isPathConnected
    ⟨(0,(z.2 : ℝ)-r-1),by simp [B]⟩
  have hLT : (L ∩ T).Nonempty :=
    ⟨((z.1 : ℝ)-r-1,(z.2 : ℝ)+r+1),by simp [L,T]⟩
  have hTR : ((L ∪ T) ∩ R).Nonempty := by
    refine ⟨((z.1 : ℝ)+r+1,(z.2 : ℝ)+r+1),Or.inr ?_,?_⟩ <;> simp [T,R]
  have hRB : (((L ∪ T) ∪ R) ∩ B).Nonempty := by
    refine ⟨((z.1 : ℝ)+r+1,(z.2 : ℝ)-r-1),Or.inr ?_,?_⟩
    · simp [R]
    · simp [B]
  have he : (planeBox z r)ᶜ = ((L ∪ T) ∪ R) ∪ B := by
    ext x
    change (¬ (((z.1 : ℝ)-r ≤ x.1 ∧ x.1 ≤ (z.1 : ℝ)+r) ∧
      ((z.2 : ℝ)-r ≤ x.2 ∧ x.2 ≤ (z.2 : ℝ)+r))) ↔
      (((x.1 < (z.1 : ℝ)-r ∧ x.2 ∈ (univ : Set ℝ)) ∨
      (x.1 ∈ (univ : Set ℝ) ∧ (z.2 : ℝ)+r < x.2)) ∨
      ((z.1 : ℝ)+r < x.1 ∧ x.2 ∈ (univ : Set ℝ))) ∨
      (x.1 ∈ (univ : Set ℝ) ∧ x.2 < (z.2 : ℝ)-r)
    simp only [not_and_or,not_le,mem_univ,and_true,true_and]
    tauto
  rw [he]
  exact ((hL.union hT hLT).union hR hTR).union hB hRB

theorem isClosed_edgeImage (a b : Site) : IsClosed (edgeImage a b) := by
  have he : edgeImage a b = edgePoint a b '' Icc (0 : ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨t,ht,h⟩
      exact ⟨t,ht,h.symm⟩
    · rintro ⟨t,ht,h⟩
      exact ⟨t,ht,h.symm⟩
  rw [he]
  exact (isCompact_Icc.image (by unfold edgePoint; fun_prop)).isClosed

def latticeGraphEdges (V : Set Site) := {e : Site × Site // e.1 ∈ V ∧ e.2 ∈ V ∧ adjacent e.1 e.2}

def latticeGraphTrace (V : Set Site) : Set Plane :=
  ⋃ e : latticeGraphEdges V, edgeImage e.val.1 e.val.2

theorem isClosed_latticeGraphTrace {V : Set Site} (hV : V.Finite) :
    IsClosed (latticeGraphTrace V) := by
  let _ : Finite V := hV.to_subtype
  let _ : Finite (latticeGraphEdges V) :=
    Finite.of_injective (fun e => ((⟨e.val.1,e.property.1⟩ : V), (⟨e.val.2,e.property.2.1⟩ : V)))
      (fun a b h => Subtype.ext (Prod.ext (congrArg (fun x : V × V => x.1.val) h)
        (congrArg (fun x : V × V => x.2.val) h)))
  exact isClosed_iUnion_of_finite fun e => isClosed_edgeImage e.val.1 e.val.2

theorem latticeGraphTrace_subset_planeBox {z : Site} {r : ℕ} {V : Set Site}
    (hV : V ⊆ boxAround z r) : latticeGraphTrace V ⊆ planeBox z r := by
  intro x hx
  obtain ⟨e,he⟩ := mem_iUnion.mp hx
  exact edgeImage_subset_planeBox (hV e.property.1) (hV e.property.2.1) he

theorem LatticeCycle.trace_subset_latticeGraphTrace (C : LatticeCycle) {V : Set Site}
    (h : C.vertices ⊆ V) : C.trace ⊆ latticeGraphTrace V := by
  intro z hz
  obtain ⟨a,ha⟩ := mem_iUnion.mp hz
  obtain ⟨ha₁,ha₂⟩ := C.edge_endpoints_mem_vertices a.property
  exact mem_iUnion.mpr ⟨⟨a.val,h ha₁,h ha₂,C.adjacent_of_mem_edges a.property⟩,ha⟩

def exteriorAnchor (z : Site) (r : ℕ) : Site := (z.1+(r : ℤ)+1,z.2)

theorem exteriorAnchor_notMem_box (z : Site) (r : ℕ) :
    exteriorAnchor z r ∉ boxAround z r := by
  rw [boxAround_eq_prod]
  intro h
  have h' : (exteriorAnchor z r).1 ≤ z.1+(r : ℤ) := h.1.2
  unfold exteriorAnchor at h'
  omega

def latticeOuterFace (V : Set Site) (z : Site) (r : ℕ) : Set Plane :=
  pathComponentIn (latticeGraphTrace V)ᶜ (sitePoint (exteriorAnchor z r))

theorem isOpen_latticeOuterFace {V : Set Site} (hV : V.Finite) (z : Site) (r : ℕ) :
    IsOpen (latticeOuterFace V z r) :=
  (isClosed_latticeGraphTrace hV).isOpen_compl.pathComponentIn _

theorem planeBox_compl_subset_latticeOuterFace {V : Set Site} {z : Site} {r : ℕ}
    (hV : V ⊆ boxAround z r) : (planeBox z r)ᶜ ⊆ latticeOuterFace V z r := by
  intro x hx
  have ha : sitePoint (exteriorAnchor z r) ∈ (planeBox z r)ᶜ :=
    fun h => exteriorAnchor_notMem_box z r ((sitePoint_mem_planeBox_iff z _ r).mp h)
  exact ((isPathConnected_planeBox_compl z r).joinedIn _ ha _ hx).mono
    (Set.compl_subset_compl.mpr (latticeGraphTrace_subset_planeBox hV))

theorem LatticeCycle.isOpen_planeInside (C : LatticeCycle) (z : Site) :
    IsOpen (pathComponentIn C.traceᶜ (sitePoint z)) := by
  have h : IsClosed C.trace := isClosed_iUnion_of_finite fun e => isClosed_edgeImage e.val.1 e.val.2
  exact h.isOpen_compl.pathComponentIn _

theorem closure_latticeOuterFace_avoids_inside {V : Set Site} {C : LatticeCycle}
    {z : Site} {r : ℕ} (hC : C.vertices ⊆ V) (hInside : C.inside z ⊆ boxAround z r) :
    closure (latticeOuterFace V z r) ⊆ (pathComponentIn C.traceᶜ (sitePoint z))ᶜ := by
  apply closure_minimal ?_ (C.isOpen_planeInside z).isClosed_compl
  intro x hOut hIn
  have hgraph := C.trace_subset_latticeGraphTrace hC
  have hline : JoinedIn C.traceᶜ (sitePoint z) (sitePoint (exteriorAnchor z r)) :=
    hIn.trans (JoinedIn.symm (JoinedIn.mono hOut (Set.compl_subset_compl.mpr hgraph)))
  exact exteriorAnchor_notMem_box z r (hInside hline)

/-- The single remaining plane graph theorem used in the multi-contact
envelope construction. It has no percolation parameters or contour
merging conclusion, and is not installed as an axiom. -/
def SimpleOuterFaceBoundary : Prop :=
  ∀ (V : Set Site) (z : Site) (r : ℕ), V.Finite → V ⊆ boxAround z r →
    3 ≤ V.ncard → ConnectedAfterDeletion V →
      ∃ E : LatticeCycle, E.vertices ⊆ V ∧ E.trace = frontier (latticeOuterFace V z r)

theorem inside_subset_of_frontier_cycle {V : Set Site} {C E : LatticeCycle}
    {z : Site} {r : ℕ} (hC : C.vertices ⊆ V) (hInside : C.inside z ⊆ boxAround z r)
    (hE : E.trace = frontier (latticeOuterFace V z r)) :
    C.inside z ⊆ E.inside z := by
  intro x hx
  change JoinedIn C.traceᶜ (sitePoint z) (sitePoint x) at hx
  refine ⟨hx.somePath,fun q hTrace => ?_⟩
  have hI : JoinedIn C.traceᶜ (sitePoint z) (hx.somePath q) := by
    have hh : JoinedIn C.traceᶜ (hx.somePath 0) (hx.somePath q) :=
      ⟨hx.somePath.subpath 0 q,fun _ => hx.somePath_mem _⟩
    simpa only [Path.source] using hh
  exact closure_latticeOuterFace_avoids_inside hC hInside
    (frontier_subset_closure (hE ▸ hTrace)) hI

theorem frontier_cycle_surrounds {V : Set Site} {C E : LatticeCycle}
    {z : Site} {r : ℕ} (hV : V.Finite) (hBox : V ⊆ boxAround z r)
    (hC : C.vertices ⊆ V) (hInside : C.inside z ⊆ boxAround z r) (hCenter : z ∉ C.vertices)
    (hE : E.trace = frontier (latticeOuterFace V z r)) : E.Surrounds z := by
  let O := latticeOuterFace V z r
  have hClosed : closure O ⊆ (pathComponentIn C.traceᶜ (sitePoint z))ᶜ :=
    closure_latticeOuterFace_avoids_inside hC hInside
  have hi : sitePoint z ∉ closure O := fun h => hClosed h (C.center_mem_inside hCenter)
  refine ⟨?_,r,?_⟩
  · intro hm
    exact hi (frontier_subset_closure (hE ▸ E.sitePoint_mem_trace hm))
  · intro x hx
    by_contra hn
    have hOut : sitePoint x ∈ O := planeBox_compl_subset_latticeOuterFace hBox
      (fun h => hn ((sitePoint_mem_planeBox_iff z x r).mp h))
    change JoinedIn E.traceᶜ (sitePoint z) (sitePoint x) at hx
    have hO : IsOpen O := isOpen_latticeOuterFace hV _ _
    have hPartition : E.traceᶜ = O ∪ interior Oᶜ := by
      rw [hE,compl_frontier_eq_union_interior,hO.interior_eq]
    have hSub : Set.range hx.somePath ⊆ O ∪ interior Oᶜ := by
      rintro y ⟨q,rfl⟩
      rw [← hPartition]
      exact hx.somePath_mem q
    have hDisj : Disjoint O (interior Oᶜ) :=
      disjoint_compl_right.mono_right interior_subset
    have hRange : Set.range hx.somePath ⊆ O :=
      (isConnected_range hx.somePath.continuous).isPreconnected.subset_left_of_subset_union
        hO isOpen_interior hDisj hSub ⟨sitePoint x,⟨1,by simp⟩,hOut⟩
    exact hi (subset_closure (hRange ⟨0,by simp⟩))

namespace AnnularCandidate

variable {center : Site} {t : ℕ}

/-- The exact FISHER exterior-envelope predicate follows from the
classical outer-face-cycle statement; the nontrivial conversion of its
graph and topology hypotheses is not taken for granted. -/
theorem exteriorEnvelope_of_simpleOuterFaceBoundary (hface : SimpleOuterFaceBoundary) :
    ExteriorEnvelope center t := by
  intro C D
  by_cases h : C.inside ⊆ D.inside ∨ D.inside ⊆ C.inside
  · exact exteriorEnvelope_of_comparable C D h
  · let V := C.boundary ∪ D.boundary
    have hV : V.Finite := (finite_boxAround center t).subset
      (union_subset C.boundary_subset_box D.boundary_subset_box)
    have hBox : V ⊆ boxAround center t := union_subset C.boundary_subset_box D.boundary_subset_box
    have hCard := C.three_le_ncard_boundary.trans (Set.ncard_le_ncard subset_union_left hV)
    have hConn := connectedAfterDeletion_union_of_twoContacts (twoContacts_of_not_inside_comparable C D h)
    obtain ⟨E,hEV,hTrace⟩ := hface V center t hV hBox hCard hConn
    have hSur : E.Surrounds center :=
      frontier_cycle_surrounds hV hBox (C := C.val) subset_union_left C.inside_subset_box C.property.1.1 hTrace
    have hAnn (x) (hx : x ∈ E.vertices) : t/2 ≤ latticeDist center x ∧ x ∈ boxAround center t := by
      rcases hEV hx with hx | hx
      · exact C.property.2 x hx
      · exact D.property.2 x hx
    let A : AnnularCandidate center t := ⟨E,hSur,hAnn⟩
    refine ⟨A,union_subset
      (inside_subset_of_frontier_cycle (C := C.val) subset_union_left C.inside_subset_box hTrace)
      (inside_subset_of_frontier_cycle (C := D.val) subset_union_right D.inside_subset_box hTrace),?_⟩
    intro x hx
    rcases hEV hx with hx | hx'
    · exact Or.inl hx
    · refine Or.inr ⟨hx',?_⟩
      intro hxI
      have ht' : sitePoint x ∈ E.trace := E.sitePoint_mem_trace hx
      exact closure_latticeOuterFace_avoids_inside (C := C.val) subset_union_left C.inside_subset_box
        (frontier_subset_closure (hTrace ▸ ht')) hxI

end AnnularCandidate

#print axioms AnnularCandidate.exteriorEnvelope_of_simpleOuterFaceBoundary

end KiwiLean.R404.Triangular
